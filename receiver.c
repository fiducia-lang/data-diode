#include <microkit.h>
#include <stdint.h>

#define SENDER_CHANNEL 1

uintptr_t buf_vaddr;

void init(void) {
    microkit_dbg_puts("RECEIVER: init\n");
}

void notified(microkit_channel channel){
    if (channel == SENDER_CHANNEL) {
        microkit_dbg_puts("RECEIVER: notified.\n");
        int i = 0;
        char ch = ((char *)buf_vaddr)[0];
        while (ch != '\0') {
            i++;
            ch = ((char *)buf_vaddr)[i];
            // TODO: logic to handle the transmitted data
        }
    }
}