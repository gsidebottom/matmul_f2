/* A stand-in for libhighs.so.1 for a build test on a machine without the real library (no download): the programs
   link and run, and any call that would solve an LP with HiGHS ends the program with a message.  Not for real runs. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
static void die(const char *f) { fprintf(stderr, "HIGHS STAND-IN: %s was called; this test build has no LP library\n", f); fflush(stderr); abort(); }
void *Highs_create(void) { static int x; return &x; }
void Highs_destroy(void *h) { (void)h; }
double Highs_getInfinity(const void *h) { (void)h; return INFINITY; }
int Highs_setBoolOptionValue(void *h, const char *o, int v) { (void)h; (void)o; (void)v; return 0; }
int Highs_setIntOptionValue(void *h, const char *o, int v) { (void)h; (void)o; (void)v; return 0; }
int Highs_setStringOptionValue(void *h, const char *o, const char *v) { (void)h; (void)o; (void)v; return 0; }
int Highs_passLp() { die("Highs_passLp"); return -1; }
int Highs_addRows() { die("Highs_addRows"); return -1; }
int Highs_run() { die("Highs_run"); return -1; }
int Highs_getSolution() { die("Highs_getSolution"); return -1; }
double Highs_getObjectiveValue() { die("Highs_getObjectiveValue"); return 0; }
int Highs_getModelStatus() { die("Highs_getModelStatus"); return -1; }
