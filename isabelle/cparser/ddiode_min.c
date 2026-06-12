/* Self-contained rendering of the ddiode.c OUTER_OUTPUT_CH drain loop, for the
 * seL4 C-to-Isabelle parser and AutoCorres.  Channel buffers are modelled as
 * arrays of buffer_descriptor (BUFFER_MAX slots, as in include/util.h) rather
 * than the original (void*)(uintptr_t)(VADDR + SIZE*idx) arithmetic, which the
 * typed-heap parser cannot interpret.  The loop is written with a `running`
 * flag (a `while` with structured exit) equivalent to the original
 * `for(;;){ ...; break; }`, so the same file flows through both the parser and
 * AutoCorres.  Control flow and the flag protocol -- including the Finding-3
 * skip-without-clear on a full destination -- are preserved. */

typedef unsigned short uint16_t;

struct buffer_descriptor {
    uint16_t data_length;
    uint16_t flags;
};

#define BUFFER_MAX 1024

struct buffer_descriptor outer_output[BUFFER_MAX];
struct buffer_descriptor inner_input[BUFFER_MAX];

unsigned outer_output_index;
unsigned inner_input_index;

void microkit_notify(int ch) { }
void copy_payload(unsigned dst, unsigned src) { }

void diode_drain(void)
{
    unsigned running = 1;
    while (running) {
        unsigned src;
        if (outer_output[outer_output_index].flags == 0) {
            running = 0;                       /* source empty: stop */
        } else {
            src = outer_output_index;
            outer_output_index++;
            if (outer_output_index == BUFFER_MAX) {
                outer_output_index = 0;
            }
            if (inner_input[inner_input_index].flags == 1) {
                running = 0;                   /* destination full: stop,
                                                  WITHOUT clearing the source
                                                  flag, index already advanced
                                                  past src (Finding 3) */
            } else {
                inner_input[inner_input_index].data_length =
                    outer_output[src].data_length;
                copy_payload(inner_input_index, src);
                inner_input[inner_input_index].flags = 1;
                microkit_notify(2);
                inner_input_index++;
                if (inner_input_index == BUFFER_MAX) {
                    inner_input_index = 0;
                }
                outer_output[src].flags = 0;   /* forwarded: clear source */
            }
        }
    }
}
