// Stand-in for the HiGHS C API.  rank333-f2's production flags give --lp 99 99, so no node LP is ever solved; the only
// calls are lpcore's start-up calibration (two one-variable LPs with optimum x = 1).  Any other use aborts.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
typedef int HInt;
static int g_runs = 0;
extern "C" {
void* Highs_create(void) { return new int(0); }
void Highs_destroy(void* h) { delete (int*)h; }
HInt Highs_run(void* h) { ++g_runs; if (g_runs > 2) { fprintf(stderr, "highs_stub: an LP was requested after calibration; this build has no LP solver\n"); abort(); } *(int*)h = 1; return 0; }
HInt Highs_setBoolOptionValue(void*, const char*, const HInt) { return 0; }
HInt Highs_setIntOptionValue(void*, const char*, const HInt) { return 0; }
HInt Highs_setDoubleOptionValue(void*, const char*, const double) { return 0; }
HInt Highs_setStringOptionValue(void*, const char*, const char*) { return 0; }
HInt Highs_addVars(void*, const HInt, const double*, const double*) { return 0; }
HInt Highs_addRows(void*, const HInt, const double*, const double*, const HInt, const HInt*, const HInt*, const double*) { return 0; }
HInt Highs_changeColsCostByRange(void*, const HInt, const HInt, const double*) { return 0; }
HInt Highs_changeObjectiveSense(void*, const HInt) { return 0; }
HInt Highs_changeColsBoundsByRange(void*, const HInt, const HInt, const double*, const double*) { return 0; }
HInt Highs_getModelStatus(const void*) { return 7; }   // kHighsModelStatusOptimal
double Highs_getObjectiveValue(const void*) { return 1.0; }
HInt Highs_getSolution(const void*, double* cv, double* cd, double* rv, double* rd) { if (cv) *cv = 1.0; if (cd) *cd = 0.0; if (rv) *rv = 1.0; if (rd) *rd = 1.0; return 0; }
HInt Highs_getNumRow(const void*) { return 0; }
HInt Highs_getSimplexIterationCount(const void*) { return 0; }
double Highs_getInfinity(const void*) { return 1e300; }
HInt Highs_clearModel(void*) { return 0; }   // the Farkas certificate generator; a run after it aborts in Highs_run
}
