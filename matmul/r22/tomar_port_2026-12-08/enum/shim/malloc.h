// Stand-in for glibc's <malloc.h> on macOS: the enumeration program calls malloc_trim after a big job.
#pragma once
#include <stdlib.h>
#include <malloc/malloc.h>
static inline int malloc_trim(size_t) { malloc_zone_pressure_relief(nullptr, 0); return 1; }
