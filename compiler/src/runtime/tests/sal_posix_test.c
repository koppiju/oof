/* Unit tests of the system layer (`sal_posix.c`). Prints "ok" and returns 0 if all pass. */
#include "../oofrt.h"

#include <stdint.h>
#include <stdio.h>
#include <string.h>

/* (the compiler defines it for a program) */
const size_t oofrt_stack_reserve = OOFRT_STACK_DEFAULT_RESERVE;

typedef int64_t lookup(uint32_t id, uint8_t *out, size_t cap);
lookup oofsal_user_name, oofsal_group_name;

/* The buffer of a lookup holds the name of the user or group and nothing else afterwards, above all no address of the
 * entry, whether the lookup succeeds or not. */
static int leaves_only_the_name(const char *what, lookup *name, uint32_t id, size_t cap) {
    uint8_t buffer[4096];
    memset(buffer, 0xAA, sizeof buffer);
    int64_t length = name(id, buffer, cap);
    for (size_t i = length > 0 ? (size_t)length : 0; i < cap; i++) {
        if (buffer[i] != 0) {
            printf("%s %u, %zu bytes: byte %zu is left\n", what, (unsigned)id, cap, i);
            return 0;
        }
    }
    return length <= (int64_t)cap && (cap == sizeof buffer || buffer[cap] == 0xAA);
}

static int lookup_leaves_only_the_name(const char *what, lookup *name) {
    int ok = 1;
    for (uint32_t id = 0; id < 1100; id++) {
        ok &= leaves_only_the_name(what, name, id, 4096);
    }
    /* a buffer that is too small for the entry, and one without room at all */
    for (size_t cap = 0; cap < 64; cap++) {
        ok &= leaves_only_the_name(what, name, 0, cap);
    }
    return ok;
}

int main(void) {
    int ok = lookup_leaves_only_the_name("user", oofsal_user_name);
    ok &= lookup_leaves_only_the_name("group", oofsal_group_name);
    puts(ok ? "ok" : "failed");
    return !ok;
}
