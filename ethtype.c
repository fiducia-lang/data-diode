#include "ethtype.h"
#include <util.h>
#include <microkit.h>

volatile uint64_t *shared_counter = (uint64_t *)(uintptr_t)0x1600000;
volatile uint32_t *eth_raw = (uint32_t *)(uintptr_t)0x2000000;

void dump_reg(const char *name, uint32_t val)
{
    char buffer[8 + 3 + 1];
    buffer[0] = '0';
    buffer[1] = 'x';
    buffer[8 + 3 - 1] = 0;
    for (unsigned i = 8 + 1 + 1; i > 1; i--)
    {
        if (i == 6)
        {
            buffer[i] = '_';
        }
        else
        {
            buffer[i] = hexchar(val & 0xf);
            val >>= 4;
        }
    }
    microkit_dbg_puts(name);
    // unsigned int l = 10 - slen(name);
    // for (unsigned i = 0; i < l; i++) {
    //     microkit_dbg_putc(' ');
    // }
    microkit_dbg_puts(": ");
    microkit_dbg_puts(buffer);
    microkit_dbg_puts("\n");
}

void dump_eth(const char *name, unsigned int x)
{
    dump_reg(name, eth_raw[x / 4]);
}

uint16_t swap16(uint16_t v)
{
    return ((v & 0xff) << 8) | (v >> 8);
}

bool ip_match(uint8_t *a, uint8_t *b)
{
    return (
        (a[0] == b[0]) &&
        (a[1] == b[1]) &&
        (a[2] == b[2]) &&
        (a[3] == b[3]));
}

void set_mac(uint8_t *dst, uint8_t *src)
{
    for (unsigned i = 0; i < 6; i++)
    {
        dst[i] = src[i];
    }
}

void set_ip(uint8_t *dst, uint8_t *src)
{
    for (unsigned i = 0; i < 4; i++)
    {
        dst[i] = src[i];
    }
}

char * ethertype_to_str(uint16_t ethertype)
{
    switch (ethertype)
    {
    case ETHERTYPE_IPV4:
        return "IPv4";
    case ETHERTYPE_ARP:
        return "ARP";
    case ETHERTYPE_WOL:
        return "Wake-on-LAN";
    case ETHERTYPE_RARP:
        return "Reverse-ARP";
    case ETHERTYPE_IPV6:
        return "IPv6";
    }
    return "<unknown ether type>";
}

uint16_t cksum(uint8_t *d, size_t len)
{
    uint32_t sum = 0; /* assume 32 bit long, 16 bit short */

    while (len > 1)
    {
        sum += *((uint16_t *)d);
        d += 2;
        len -= 2;
    }

    if (len > 0)
    { /* take care of left over byte */
        sum += (uint16_t)*d;
    }

    while (sum >> 16)
    {
        sum = (sum & 0xFFFF) + (sum >> 16);
    }

    return ~sum;
}

void get_mac_addr(volatile struct regs *reg, uint8_t *mac)
{
    // Set unique MAC addresses for known components
    if (mycmp(microkit_name, "eth_outer") == 0) {
        mac[0] = 0x00; mac[1] = 0x16; mac[2] = 0x3e;
        mac[3] = 0x12; mac[4] = 0x34; mac[5] = 0x56; // outer MAC
    } else if (mycmp(microkit_name, "eth_inner") == 0) {
        mac[0] = 0x00; mac[1] = 0x16; mac[2] = 0x3e;
        mac[3] = 0xab; mac[4] = 0xcd; mac[5] = 0xef; // inner MAC
    } else {
        // Original hardware reading logic for other components
        uint32_t l, h;
        l = reg->paddr1;
        h = reg->paddr2;

        mac[0] = l >> 24;
        mac[1] = l >> 16 & 0xff;
        mac[2] = l >> 8 & 0xff;
        mac[3] = l & 0xff;
        mac[4] = h >> 24;
        mac[5] = h >> 16 & 0xff;
    }
}

int mac_match(uint8_t *m1, uint8_t *m2)
{
    return (
        (m1[0] == m2[0]) &&
        (m1[1] == m2[1]) &&
        (m1[2] == m2[2]) &&
        (m1[3] == m2[3]) &&
        (m1[4] == m2[4]) &&
        (m1[5] == m2[5]));
}

void dump_mac(uint8_t *mac)
{
    for (unsigned i = 0; i < 6; i++)
    {
        microkit_dbg_putc(hexchar((mac[i] >> 4) & 0xf));
        microkit_dbg_putc(hexchar(mac[i] & 0xf));
        if (i < 5)
        {
            microkit_dbg_putc(':');
        }
    }
}

void get_ip_addr(uint8_t *ip)
{
    if (mycmp(microkit_name, "eth_outer") == 0) {
        ip[0] = 10; ip[1] = 141; ip[2] = 2; ip[3] = 80; // outer IP
    } else if (mycmp(microkit_name, "eth_inner") == 0) {
        ip[0] = 10; ip[1] = 141; ip[2] = 2; ip[3] = 81; // inner IP
    } else {
        // Default IP for unknown components
        ip[0] = 10; ip[1] = 141; ip[2] = 2; ip[3] = 100;
    }
}

void dump_ip(uint8_t *ip)
{
    for (unsigned i = 0; i < 4; i++)
    {
        put8(ip[i]);
        if (i < 3)
        {
            microkit_dbg_putc('.');
        }
    }
}