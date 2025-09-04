#include <microkit.h>
#include <stdint.h>

#define RECERIVER_CHANNEL 1

uintptr_t buf_vaddr;

void init(void) {
    microkit_dbg_puts("SENDER: init\n");
}

void notified(microkit_channel channel){
    if (channel == RECERIVER_CHANNEL) {
        microkit_dbg_puts("SENDER: notified by RECEIVER. Data received successfully!\n");
    }
}