/* Foreign functions for the raw-pointer family: each hands a read-only pointer back writable, the way `strchr`
 * and `strtod` do in C. `run.py` compiles this file and links it into programs that declare one of them. */
#include <stdint.h>

/* returns its argument without const */
void *ex_unconst(const void *p) { return (void *)p; }

/* stores a writable pointer to the text through the out-parameter */
int ex_endp(const char *s, char **end) {
    *end = (char *)s;
    return 0;
}

/* stores the address of the text as an integer through the out-parameter */
int ex_endp_int(const char *s, uintptr_t *out) {
    *out = (uintptr_t)s;
    return 0;
}

/* the out-parameter is given as an integer that holds its address */
int ex_endp_addr(const char *s, uintptr_t out) {
    *(const char **)out = s;
    return 0;
}
