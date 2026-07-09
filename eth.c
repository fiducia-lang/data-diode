/*
 * Ethernet driver for the data diode, backed by a QEMU virtio-net device
 * (data-diode#4). Replaces the modelled i.MX ENET register file and the
 * in-guest `simulate` PD: eth_outer/eth_inner now bind real virtio NICs
 * and are driven by host traffic. The diode data path (eth_outer_output →
 * ddiode → eth_inner_input, via the buffer_descriptor slot protocol) and
 * the eth↔ddiode channels are unchanged.
 *
 * One binary serves both eth PDs, dispatched by microkit_name.
 */
#include <stdbool.h>
#include <stdint.h>

#include <microkit.h>

#include <ethtype.h>
#include <util.h>

#include "virtio_net.h"

/* Channels to ddiode (unchanged ids). */
#define OUTPUT_CH 1 /* eth_outer → ddiode: forwarded frame available */
#define INPUT_CH 2  /* ddiode → eth_inner: deliver a slot */
#define IRQ_CH 3    /* virtio-net device interrupt */

/* Loader-patched symbols. vwin: shared virtio-mmio window; dma: this PD's
 * virtio ring/buffer region; output/input_buffer: the diode slot rings. */
uintptr_t vwin_vaddr;
uintptr_t dma_vaddr;
uintptr_t dma_paddr;
uintptr_t output_buffer_vaddr; /* eth_outer_output (outer) */
uintptr_t input_buffer_vaddr;  /* eth_inner_input  (inner) */
#define OUTPUT_BUFFER output_buffer_vaddr
#define INPUT_BUFFER input_buffer_vaddr

/* Fixed identity — the host addresses ping/ARP here; foreign-destination
 * frames are what the diode forwards. */
static uint8_t mac[6] = {0x00, 0x16, 0x3e, 0x12, 0x34, 0x56};
static uint8_t my_ip[4] = {10, 141, 2, 80};
static uint8_t broadcast_mac[6] = {0xff, 0xff, 0xff, 0xff, 0xff, 0xff};

static unsigned output_index = 0;
static unsigned input_index = 0;

static uint8_t frame[VIRTIO_NET_BUF_SIZE];
static uint8_t scratch[VIRTIO_NET_BUF_SIZE];

static bool is_outer(void)
{
    return mycmp((char *)microkit_name, "eth_outer") == 0;
}

/* Build an ARP/ICMP-echo reply for `frame` (len bytes) into `scratch`;
 * returns reply length, or 0 if not a request addressed to us. */
static uint16_t build_reply(uint16_t len)
{
    struct eth_header *hdr = (struct eth_header *)frame;
    mycpy(scratch, frame, len);
    struct eth_header *reply = (struct eth_header *)scratch;
    set_mac(reply->dest_mac, hdr->src_mac);
    set_mac(reply->src_mac, mac);

    if (swap16(hdr->ethertype) == ETHERTYPE_ARP) {
        struct arp *a = (struct arp *)&reply->payload[0];
        if (!ip_match(a->tpa, my_ip)) {
            return 0;
        }
        a->oper = swap16(2);
        set_mac(a->tha, a->sha);
        set_ip(a->tpa, a->spa);
        set_mac(a->sha, mac);
        set_ip(a->spa, my_ip);
        return len;
    }

    struct ip *ip_hdr = (struct ip *)&reply->payload[0];
    if (ip_hdr->protocol != 1) {
        return 0; /* not ICMP */
    }
    uint8_t hlen = (uint8_t)((ip_hdr->ver_ihl & 0xf) * 4);
    struct icmp *icmp_hdr = (struct icmp *)(&reply->payload[hlen]);
    if (icmp_hdr->type != 8) {
        return 0; /* not an echo request */
    }
    set_ip(ip_hdr->dest_address, ip_hdr->source_address);
    set_ip(ip_hdr->source_address, my_ip);
    icmp_hdr->type = 0; /* echo reply */
    icmp_hdr->checksum = 0;
    icmp_hdr->checksum = cksum((uint8_t *)icmp_hdr, (size_t)(swap16(ip_hdr->len) - hlen));
    return len;
}

/* eth_outer: drain the NIC receive queue — forward foreign frames across
 * the diode, answer ARP/ping addressed to us. */
static void handle_rx(void)
{
    uint16_t len;
    while (virtio_net_rx(frame, &len)) {
        if (len < sizeof(struct eth_header)) {
            continue;
        }
        struct eth_header *hdr = (struct eth_header *)frame;
        bool for_us = mac_match(hdr->dest_mac, mac) || mac_match(hdr->dest_mac, broadcast_mac);

        if (!for_us) {
            /* Forward to ddiode via the shared slot ring. */
            volatile struct buffer_descriptor *bd =
                (void *)(uintptr_t)(OUTPUT_BUFFER + (BUFFER_SIZE * output_index));
            volatile void *slot =
                (void *)(uintptr_t)(OUTPUT_BUFFER + (BUFFER_SIZE * output_index) + DATA_OFFSET);
            if (bd->flags == 1) {
                microkit_dbg_puts(microkit_name);
                microkit_dbg_puts(": dropping packet, no space in channel buffer\n");
            } else {
                bd->data_length = len;
                mycpy((void *)slot, frame, len);
                bd->flags = 1;
                advance_buffer_index(&output_index, BUFFER_MAX);
                microkit_dbg_puts(microkit_name);
                microkit_dbg_puts(": forward -> o2d\n");
                microkit_notify(OUTPUT_CH);
            }
            continue;
        }

        uint16_t rlen = build_reply(len);
        if (rlen) {
            virtio_net_tx(scratch, rlen);
            microkit_dbg_puts(microkit_name);
            microkit_dbg_puts(": replied\n");
        }
    }
}

/* eth_inner: deliver every ready slot from the diode out the NIC. */
static void deliver_input(void)
{
    for (;;) {
        volatile struct buffer_descriptor *bd =
            (void *)(uintptr_t)(INPUT_BUFFER + (BUFFER_SIZE * input_index));
        volatile void *slot =
            (void *)(uintptr_t)(INPUT_BUFFER + (BUFFER_SIZE * input_index) + DATA_OFFSET);
        if (bd->flags == 0) {
            break;
        }
        uint16_t len = bd->data_length;
        mycpy(scratch, (void *)slot, len);
        virtio_net_tx(scratch, len);
        microkit_dbg_puts(microkit_name);
        microkit_dbg_puts(": delivered\n");
        bd->flags = 0;
        advance_buffer_index(&input_index, BUFFER_MAX);
    }
}

void init(void)
{
    microkit_dbg_puts(microkit_name);
    microkit_dbg_puts(": init function running\n");
    /* Outer NIC is the first -device (higher mmio slot → nth=1); inner is
     * the second (nth=0). See datadiode.system for the IRQ/slot pairing. */
    int rc = virtio_net_up(vwin_vaddr, is_outer() ? 1 : 0, dma_vaddr, dma_paddr);
    microkit_dbg_puts(microkit_name);
    microkit_dbg_puts(rc >= 0 ? ": virtio-net up\n" : ": FAIL virtio-net init\n");
}

void notified(microkit_channel ch)
{
    switch (ch) {
        case IRQ_CH:
            virtio_net_ack();
            if (is_outer()) {
                handle_rx();
            } else {
                /* Inner NIC RX is unused by the diode; drain and drop so
                 * nothing flows inner → outer. */
                uint16_t len;
                while (virtio_net_rx(frame, &len)) {
                }
            }
            break;

        case INPUT_CH:
            deliver_input();
            break;

        case OUTPUT_CH:
            break; /* ack from ddiode */

        default:
            microkit_dbg_puts(microkit_name);
            microkit_dbg_puts(": notification on unexpected channel\n");
            break;
    }
}
