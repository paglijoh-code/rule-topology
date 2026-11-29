/* independent streaming exact table for C1: Sub{1,2,5,6} -> Sub{2,3,6} -> [g(a)=g(b)], g(a)=a%5.
   Keeps last 8 rows per layer; per-row width w(a); upper reads past a row's width use its Q-periodic extension,
   and every row is checked: (running max of last Q-defect) + m <= w - Q   (Lemma 0 / row lock). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#define M 8
static int S[2][4] = {{1,2,5,6},{2,3,6,0}}; static int nS[2] = {4,3}; static long Q[2] = {70,5};
int main(int argc, char **argv) {
    long A = atol(argv[1]), D = atol(argv[2]); FILE *cf = fopen(argv[3], "r"); FILE *of = fopen(argv[4], "wb");
    long nc = 0, cap = 1 << 16, *cp = malloc(cap * sizeof(long)), v;
    while (fscanf(cf, "%ld", &v) == 1) { if (nc == cap) { cap *= 2; cp = realloc(cp, cap * sizeof(long)); } cp[nc++] = v; }
    unsigned char *buf[2][M]; long w[2][M]; long fmax[2] = {0,0};
    for (int i = 0; i < 2; i++) for (int k = 0; k < M; k++) { buf[i][k] = calloc(D, 1); w[i][k] = D; }
    long ci = 0, minroom = D;
    for (long a = 0; a <= A; a++) {
        long W = (long)(5.6 * sqrt((double)a)) + 1600; if (W > D) { fprintf(stderr, "D too small at %ld\n", a); return 3; }
        for (int i = 1; i >= 0; i--) {
            unsigned char *row = buf[i][a % M]; w[i][a % M] = W;
            const unsigned char *xr = buf[1][a % M];
            for (long d = 0; d < W; d++) {
                int x = (i == 1) ? ((a % 5) != ((a + d) % 5)) : !xr[d];
                if (!x) { row[d] = 0; continue; }
                int vv = 1;
                for (int k = 0; k < nS[i] && vv; k++) {
                    long s = S[i][k];
                    if (a - s >= 0) { long j = d + s; long wu = w[i][(a - s) % M]; while (j >= wu) j -= Q[i];
                        if (buf[i][(a - s) % M][j]) { vv = 0; break; } }
                    if (d >= s) { if (row[d - s]) vv = 0; }
                    else if (a + d - s >= 0) { if (buf[i][(a + d - s) % M][s - d]) vv = 0; }
                }
                row[d] = vv;
            }
            long e = 0; for (long d = W - Q[i] - 1; d >= 0; d--) if (row[d] != row[d + Q[i]]) { e = d + 1; break; }
            if (e > fmax[i]) fmax[i] = e;
            long f = fmax[i]; if (i == 0 && fmax[1] > f) f = fmax[1];
            long room = W - Q[i] - (f + 6); if (room < minroom) minroom = room;
            if (room < 0) { fprintf(stderr, "ROOM FAIL layer %d row %ld e %ld W %ld\n", i, a, e, W); return 4; }
        }
        while (ci < nc && cp[ci] < a) ci++;
        if (ci < nc && cp[ci] == a) {
            fwrite(&a, sizeof a, 1, of); fwrite(&W, sizeof W, 1, of);
            for (int k = 5; k >= 0; k--) {       /* rows a-5..a, each padded/truncated to W by its own periodic extension */
                long ar = a - k; unsigned char *r = buf[0][ar % M]; long wu = w[0][ar % M];
                for (long d = 0; d < W; d++) { long j = d; while (j >= wu) j -= Q[0]; fputc(r[j], of); }
            }
            fflush(of);
        }
        if (a % 200000 == 0) { fprintf(stderr, "row %ld W %ld fmax %ld %ld minroom %ld\n", a, W, fmax[0], fmax[1], minroom); }
    }
    fprintf(stderr, "DONE A %ld fmax %ld %ld minroom %ld\n", A, fmax[0], fmax[1], minroom);
    return 0;
}
