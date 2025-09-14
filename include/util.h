#ifndef UTIL_H
#define UTIL_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

char decchar(unsigned int v);
void put8(uint8_t x);
char hexchar(unsigned int v);
void puthex16(uint16_t x);
void puthex32(uint32_t x);
void puthex64(uint64_t x);
void mycpy(volatile void *dst, volatile void *src, unsigned int length);
int mycmp(char *a, char *b);
unsigned int slen(const char *c);
static void dump_hex(const uint8_t *d, unsigned int length);

#ifdef __cplusplus
}
#endif

#endif