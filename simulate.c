/*
 * Simplified Network Traffic Simulator for Data Diode Testing
 *
 * This simulator operates without GPT timer dependency:
 * 1. Generates packets immediately in init()
 * 2. Uses simple counter-based packet generation
 * 3. Responds to notifications for ongoing packet generation
 */

#include <stdint.h>
#include <stdbool.h>
#include <microkit.h>
#include <ethtype.h>
#include <util.h>

#define OUTER_INPUT_CH 1   /* Channel to send packets to outer ethernet INPUT_CH */
#define SIM_IRQ_CH 2       /* Channel to simulate hardware IRQ to outer ethernet */

/* Configuration */
static uint8_t target_mac[6] = {0x00, 0x16, 0x3e, 0x12, 0x34, 0x56}; /* Target MAC address */
static uint8_t our_mac[6] = {0x00, 0x16, 0x3e, 0xab, 0xcd, 0xef};    /* Our MAC address */
static uint8_t target_ip[4] = {10, 141, 2, 80};                      /* Target IP (outer eth) */
static uint8_t our_ip[4] = {10, 141, 2, 100};                        /* Our IP address */

/* Shared buffers */
uint64_t output_buffer_vaddr;     /* For shared memory transmission (INPUT_CH) */

/* Direct access to ethernet hardware buffers */
uintptr_t ring_buffer_vaddr;      /* Ring buffer with RBD/TBD descriptors */
uintptr_t packet_buffer_vaddr;    /* Packet buffer with actual packet data */
uintptr_t ring_buffer_paddr;      /* Physical address of ring buffer */
uintptr_t packet_buffer_paddr;    /* Physical address of packet buffer */

#define OUTPUT_BUFFER output_buffer_vaddr
/* Use existing definitions from util.h: BUFFER_SIZE, DATA_OFFSET, BUFFER_MAX */

/* Ring buffer management */
static unsigned output_index = 0;      /* For shared memory packets */
static unsigned rx_sim_index = 0;      /* For RX simulation packets */
static unsigned packet_counter = 0;
static unsigned timer_count = 0;        /* Simple timer counter */
static unsigned random_seed = 0x12345678; /* Simple PRNG seed */

/* Ethernet hardware structures */
volatile struct rbd *rbd;  /* Receive Buffer Descriptors */
volatile struct tbd *tbd;  /* Transmit Buffer Descriptors */

/* Simple pseudo-random number generator */
static uint32_t simple_rand(void) {
    random_seed = random_seed * 1664525 + 1013904223; /* Linear congruential generator */
    return random_seed;
}

/* Helper function to setup Ethernet header */
static void setup_eth_header(struct eth_header *eth, uint8_t *dest_mac, uint8_t *src_mac) {
    set_mac(eth->dest_mac, dest_mac);
    set_mac(eth->src_mac, src_mac);
    eth->ethertype = swap16(ETHERTYPE_IPV4);
}

/* Helper function to setup IP header */
static void setup_ip_header(struct ip *ip_hdr, uint8_t protocol, uint16_t total_len, uint8_t *src_ip, uint8_t *dest_ip) {
    ip_hdr->ver_ihl = 0x45;  /* Version 4, header length 20 bytes */
    ip_hdr->tos = 0;
    ip_hdr->len = swap16(total_len);
    ip_hdr->ident = swap16(packet_counter);
    ip_hdr->flags_frag = 0;
    ip_hdr->ttl = 64;
    ip_hdr->protocol = protocol;
    set_ip(ip_hdr->source_address, src_ip);
    set_ip(ip_hdr->dest_address, dest_ip);
    ip_hdr->checksum = cksum((uint8_t *)ip_hdr, 20);
}

/* Helper function to setup UDP header */
static void setup_udp_header(uint8_t *udp_start, uint16_t src_port, uint16_t dst_port, uint16_t length) {
    uint16_t *udp_src_port = (uint16_t *)udp_start;
    uint16_t *udp_dst_port = (uint16_t *)(udp_start + 2);
    uint16_t *udp_length = (uint16_t *)(udp_start + 4);
    uint16_t *udp_checksum = (uint16_t *)(udp_start + 6);

    *udp_src_port = swap16(src_port);
    *udp_dst_port = swap16(dst_port);
    *udp_length = swap16(length);
    *udp_checksum = 0; /* Skip UDP checksum for simplicity */
}

/* Helper function to finalize RX packet (cache flush and RBD setup) */
static void finalize_rx_packet(volatile uint8_t *packet_data, uint16_t packet_length) {
    /* Flush cache to ensure data is written to memory */
    seL4_ARM_VSpace_CleanInvalidate_Data(3, (uintptr_t)packet_data, ((uintptr_t)packet_data) + packet_length);

    /* Update receive buffer descriptor - simulate hardware reception */
    rbd[rx_sim_index].data_length = packet_length;
    rbd[rx_sim_index].flags = 0; /* Clear empty bit - packet ready for processing */
    if (rx_sim_index == RBD_COUNT - 1) {
        rbd[rx_sim_index].flags |= (1 << 13); /* Set wrap bit for last buffer */
    }
}

/* Helper function to advance RX simulation index */
static void advance_rx_index(void) {
    rx_sim_index++;
    if (rx_sim_index == RBD_COUNT) {
        rx_sim_index = 0;
    }
}

/* Generate packet destined for inner network (will pass through data diode) */
static void gen_forward(void) {
    /* Check if receive buffer descriptor is available */
    if (!(rbd[rx_sim_index].flags & (1 << 15))) {
        microkit_dbg_puts("SIMULATE: RX descriptor not empty, dropping passthrough packet\n");
        return;
    }

    /* Get packet buffer location for this descriptor */
    volatile uint8_t *packet_data = (volatile uint8_t *)(packet_buffer_vaddr + (rx_sim_index * PACKET_BUFFER_SIZE));
    struct eth_header *eth = (struct eth_header *)packet_data;

    /* Setup packet headers */
    uint8_t external_mac[6] = {0x02, 0x42, 0xac, 0x11, 0x00, 0x02}; /* External source MAC */
    uint8_t inner_mac[6] = {0x00, 0x16, 0x3e, 0xab, 0xcd, 0xef};     /* Inner ethernet MAC (target) */
    uint8_t external_ip[4] = {192, 168, 1, 50}; /* External source IP */
    uint8_t inner_ip[4] = {10, 141, 2, 81};     /* Inner ethernet IP (target) */

    setup_eth_header(eth, inner_mac, external_mac);
    setup_ip_header((struct ip *)eth->payload, 17, 48, external_ip, inner_ip); /* UDP protocol, total length 48 */
    setup_udp_header(eth->payload + 20, 8080, 9090, 28); /* UDP header (8) + data (20) */

    /* Add test data */
    uint8_t *data = eth->payload + 20 + 8;
    for (int i = 0; i < 20; i++) {
        data[i] = 0x50 + (i % 10); /* Pattern: PQRSTUVWXY... */
    }

    uint16_t packet_length = 14 + 20 + 8 + 20; /* Ethernet + IP + UDP + data */
    finalize_rx_packet(packet_data, packet_length);

    microkit_dbg_puts("SIMULATE: Generated passthrough packet #");
    put8(packet_counter);
    microkit_dbg_puts(" for data diode forwarding\n");

    advance_rx_index();
    microkit_notify(SIM_IRQ_CH);
}

/* Simulate hardware RX packet (ICMP ping from external network) */
static void gen_ping(void) {
    /* Check if receive buffer descriptor is available */
    if (!(rbd[rx_sim_index].flags & (1 << 15))) {
        microkit_dbg_puts("SIMULATE: RX descriptor not empty, dropping ping packet\n");
        return;
    }

    /* Get packet buffer location for this descriptor */
    volatile uint8_t *packet_data = (volatile uint8_t *)(packet_buffer_vaddr + (rx_sim_index * PACKET_BUFFER_SIZE));
    struct eth_header *eth = (struct eth_header *)packet_data;

    /* Setup packet headers */
    uint8_t external_mac[6] = {0x02, 0x42, 0xac, 0x11, 0x00, 0x02}; /* Simulated external MAC */
    uint8_t external_ip[4] = {10, 141, 2, 50}; /* External device IP */

    setup_eth_header(eth, target_mac, external_mac);
    setup_ip_header((struct ip *)eth->payload, 1, 28, external_ip, target_ip); /* ICMP protocol, total length 28 */

    /* Build ICMP header */
    struct icmp *icmp_hdr = (struct icmp *)(eth->payload + 20);
    icmp_hdr->type = 8; /* Echo request */
    icmp_hdr->code = 0;
    icmp_hdr->checksum = 0;
    icmp_hdr->rest_of_header = swap16(packet_counter); /* Use packet counter as ping ID */
    icmp_hdr->checksum = cksum((uint8_t *)icmp_hdr, 8); /* Calculate ICMP checksum */

    uint16_t packet_length = 14 + 20 + 8; /* Ethernet + IP + ICMP headers */
    finalize_rx_packet(packet_data, packet_length);

#if 1
    microkit_dbg_puts(microkit_name);
    microkit_dbg_puts(": Simulated RX ping packet #");
    put8(packet_counter);
    microkit_dbg_puts(" written to hardware buffer ");
    put8(rx_sim_index);
    microkit_dbg_puts("\n");
#endif

    advance_rx_index();
    microkit_notify(SIM_IRQ_CH);
}

/* Generate data packet via shared memory (simulates internal component) */
static void gen_data(void) {
    volatile struct buffer_descriptor *bd = (void *)(uintptr_t)(OUTPUT_BUFFER + (BUFFER_SIZE * output_index));
    volatile uint8_t *packet_data = (void *)(uintptr_t)(OUTPUT_BUFFER + (BUFFER_SIZE * output_index) + DATA_OFFSET);

    if (bd->flags == 1) {
        microkit_dbg_puts(microkit_name);
        microkit_dbg_puts(": Output buffer full, dropping data packet\n");
        return;
    }

    /* Setup packet headers */
    struct eth_header *eth = (struct eth_header *)packet_data;
    uint8_t external_mac[6] = {0x02, 0x00, 0x00, 0x00, 0x00, 0x01}; /* Different source MAC */
    uint8_t external_ip[4] = {192, 168, 1, 100}; /* External source IP */
    uint8_t internal_ip[4] = {10, 141, 2, 200};  /* Internal destination IP */

    setup_eth_header(eth, target_mac, external_mac);
    setup_ip_header((struct ip *)eth->payload, 17, 48, external_ip, internal_ip); /* UDP protocol, total length 48 */
    setup_udp_header(eth->payload + 20, 12345, 54321, 28); /* UDP header (8) + data (20) */

    /* Add test data */
    uint8_t *data = eth->payload + 20 + 8;
    for (int i = 0; i < 20; i++) {
        data[i] = 0x40 + (i % 26); /* Simple pattern: @ABCDEFGH... */
    }

    /* Set buffer descriptor */
    bd->data_length = 14 + 20 + 8 + 20; /* Ethernet + IP + UDP + data */
    bd->flags = 1; /* Mark as ready */

#if 1
    microkit_dbg_puts(microkit_name);
    microkit_dbg_puts(": Generated shared memory packet #");
    put8(packet_counter);
    microkit_dbg_puts(" for transmission\n");
#endif

    /* Advance output index */
    output_index++;
    if (output_index == BUFFER_MAX) {
        output_index = 0;
    }

    microkit_notify(OUTER_INPUT_CH);
}

/* Periodic packet generation function - can be called from any context */
static void gen_packet(void) {
    timer_count++;

    /* Generate packets based on timer count and randomness */
    uint32_t rand_val = simple_rand();

    packet_counter++;

    /* 40% ping, 30% data packet, 30% passthrough packet */
    uint32_t packet_type = rand_val % 100;
    if (packet_type < 40) {
        gen_ping();
    } else if (packet_type < 70) {
        gen_data();
    } else {
        gen_forward();
    }
}

/* Initialization */
void init(void) {
    microkit_dbg_puts(microkit_name);
    microkit_dbg_puts(": Simple network traffic simulator initialized\n");

    output_index = 0;
    rx_sim_index = 0;
    packet_counter = 0;
    timer_count = 0;

    /* Initialize random seed with some variation */
    random_seed = 0x12345678 + (uint32_t)((uintptr_t)&output_index);

    /* Initialize ethernet hardware buffer pointers */
    rbd = (volatile struct rbd *)ring_buffer_vaddr;
    tbd = (volatile struct tbd *)(ring_buffer_vaddr + (sizeof(struct rbd) * RBD_COUNT));

#if 0
    microkit_dgb_puts(microkit_name);
    microkit_dbg_puts(": Initialized hardware buffer access\n");
    microkit_dbg_puts("    -- RBD at ");
    puthex64((uint64_t)rbd);
    microkit_dbg_puts(", TBD at ");
    puthex64((uint64_t)tbd);
    microkit_dbg_puts("\n");
#endif
    
    for (int i = 0; i < 10; i++) {
        gen_packet();
    }
}

/* Handle notifications */
void notified(microkit_channel ch) {
    /* Call periodic packet generation on any notification */
    gen_packet();

    switch (ch) {
        case OUTER_INPUT_CH:
            /* Acknowledgment from outer ethernet INPUT_CH */
            microkit_dbg_puts("SIMULATE: Got INPUT_CH notification\n");
            break;

        case SIM_IRQ_CH:
            /* Acknowledgment from outer ethernet IRQ_CH */
            microkit_dbg_puts("SIMULATE: Got IRQ_CH notification\n");
            break;

        default:
            microkit_dbg_puts("SIMULATE: Unexpected notification on channel ");
            put8(ch);
            microkit_dbg_puts("\n");
            break;
    }
}