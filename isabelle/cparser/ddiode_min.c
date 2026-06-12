/* Self-contained rendering of the ddiode.c OUTER_OUTPUT_CH drain loop,
 * for the seL4 C-to-Isabelle parser.  The channel buffers are modelled as
 * arrays of buffer_descriptor (BUFFER_MAX slots, as in include/util.h),
 * instead of the original int-to-pointer address arithmetic, which the
 * typed-heap C parser cannot give semantics to.  Control flow and the
 * flag protocol (including the Finding-3 skip-without-clear on a full
 * destination) are preserved verbatim.  Payload copy and the notify are
 * abstracted to external stubs. */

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
    for (;;) {
        unsigned src;

        if (outer_output[outer_output_index].flags == 0) {
            break;
        }

        src = outer_output_index;
        outer_output_index++;
        if (outer_output_index == BUFFER_MAX) {
            outer_output_index = 0;
        }

        if (inner_input[inner_input_index].flags == 1) {
            /* destination full: break WITHOUT clearing the source flag,
             * with outer_output_index already advanced past src (Finding 3) */
            break;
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
        }
        outer_output[src].flags = 0;
    }
}
