/* bfchain N K S_0 S_1 ... S_K OUTPREFIX
   Independent brute force for the chain game Sub(S_0) -> Sub(S_1) -> ... -> Sub(S_K) on two heaps,
   by game semantics only: a position is (mode i, a, b); in mode i a player subtracts some s in S_i from
   one heap, or (if i < K) pushes: the position (a, b) stays and the mode becomes i+1 (each push once).
   Normal play: the player with no move loses.  P = previous-player win.  No Grundy theory is used, the
   last mode is solved as a two-heap game by the same DP, and both halves of each table are computed
   (no symmetry shortcut).  [0,N]^2 is closed under moves, so the tables are exact.
   Writes OUTPREFIX.i = (N+1)*(N+1) bytes, row-major P_i[a][b], for i = 0..K. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: bfchain N K S_0 .. S_K OUTPREFIX\n"); return 2; }
    long N = atol(argv[1]); int K = atoi(argv[2]);
    if (argc != 3 + K + 1 + 1) { fprintf(stderr, "need K+1 sets\n"); return 2; }
    int S[16][32], n[16];
    for (int i = 0; i <= K; i++) {
        char buf[256]; strncpy(buf, argv[3 + i], 255); buf[255] = 0; n[i] = 0;
        for (char *t = strtok(buf, ","); t; t = strtok(NULL, ",")) S[i][n[i]++] = atoi(t);
    }
    long W = N + 1;
    unsigned char **P = malloc((K + 1) * sizeof *P);
    for (int i = 0; i <= K; i++) P[i] = calloc(W * W, 1);
    for (long a = 0; a <= N; a++)
        for (long b = 0; b <= N; b++)
            for (int i = K; i >= 0; i--) {
                int win = 0;   /* current player wins iff some move reaches a P-position */
                if (i < K && P[i + 1][a * W + b]) win = 1;
                for (int j = 0; j < n[i] && !win; j++) {
                    long s = S[i][j];
                    if (s <= a && P[i][(a - s) * W + b]) win = 1;
                    if (s <= b && P[i][a * W + (b - s)]) win = 1;
                }
                P[i][a * W + b] = (unsigned char)!win;
            }
    for (int i = 0; i <= K; i++) {
        char nm[1024]; snprintf(nm, sizeof nm, "%s.%d", argv[3 + K + 1], i);
        FILE *f = fopen(nm, "wb"); fwrite(P[i], 1, W * W, f); fclose(f);
    }
    return 0;
}
