/* strip.c A B OUTPREFIX : referee's own brute force for E1 on the strip rows 0..A-1, columns 0..B.
   Game semantics only (three modes, push = move to next mode, normal play). The strip is closed under moves.
   Memoised win/lose by forward DP in (b outer? no: a outer, b inner) order; any order with a+b increasing works.
   Writes OUTPREFIX.0 and OUTPREFIX.1 : A*(B+1) bytes row-major, 1 = P-position. */
#include <stdio.h>
#include <stdlib.h>
static const int S0[] = {1,3,4,5,6}, S1[] = {1,4}, S2[] = {2,4,6};
static const int *SS[3] = {S0, S1, S2}; static const int NS[3] = {5, 2, 3};
int main(int argc, char **argv) {
    long A = atol(argv[1]), B = atol(argv[2]), W = B + 1;
    unsigned char *P[3];
    for (int i = 0; i < 3; i++) P[i] = calloc((size_t)A * W, 1);
    for (long a = 0; a < A; a++) for (long b = 0; b <= B; b++)
        for (int i = 2; i >= 0; i--) {
            int canwin = (i < 2) && P[i + 1][a * W + b];        /* push into a P-position */
            for (int j = 0; j < NS[i] && !canwin; j++) {
                int s = SS[i][j];
                if (a >= s && P[i][(a - s) * W + b]) canwin = 1;
                if (b >= s && P[i][a * W + b - s]) canwin = 1;
            }
            P[i][a * W + b] = !canwin;
        }
    for (int i = 0; i < 2; i++) {
        char nm[2048]; snprintf(nm, sizeof nm, "%s.%d", argv[3], i);
        FILE *f = fopen(nm, "wb"); fwrite(P[i], 1, (size_t)A * W, f); fclose(f);
    }
    return 0;
}
