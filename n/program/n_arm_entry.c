/* Convert the host process arguments to the program's N tree. */
#include "n_program.h"

extern NInt n_entry(NTree arguments);

int main(int argc, char **argv) {
    return (int)n_entry(rt_args(argc, argv));
}
