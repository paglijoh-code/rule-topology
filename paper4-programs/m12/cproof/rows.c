/* rows A D K Q_0..Q_{K-1} S_0..S_{K-1} gpre gper gpat OUT   (M12 cproof, Johnny Paglino)
   Exact row form r_i(a,d) = P_i(a,a+d), a <= A, d < D, for the push chain Sub(S_0) -> ... -> Sub(S_{K-1}) -> [g(a)=g(b)].
   Row a of layer i is computed left to right from (R_i): r(a,d) = x_a(d) * prod_s (1 - r(a-s,d+s)) * prod_s (1 - c_s),
   x_a(d) = 1 - r_{i+1}(a,d) (layer K-1: [g(a) != g(a+d)]), c_s = r(a,d-s) if d >= s else the mirror cell r(a+d-s, s-d).
   An upper read at column j >= D uses the periodic extension r(a-s, j - kQ_i) into [D-Q_i, D). That read is exact iff
   row a-s is Q_i-periodic on [D-Q_i-? , inf); the verifier (cert.py) proves this by the row lock (P0) for every row, so
   every value written here is the true P_i once (P0) passes (CPROOF.md Lemma 0). Absent cells (index < 0) count as 0.
   Output: OUT.i, (A+1)*D bytes (0/1), row-major. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int gpre, gper, gpat[4096];
static inline int g(long h) { return h < gpre ? gpat[h] : gpat[gpre + (h - gpre) % gper]; }
int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage\n"); return 2; }
    long A = atol(argv[1]), D = atol(argv[2]); int K = atoi(argv[3]);
    if (argc != 4 + 2 * K + 4) { fprintf(stderr, "bad args\n"); return 2; }
    long Q[8]; int S[8][32], n[8] = {0};
    for (int i = 0; i < K; i++) Q[i] = atol(argv[4 + i]);
    for (int i = 0; i < K; i++) for (char *t = strtok(argv[4 + K + i], ","); t; t = strtok(NULL, ",")) S[i][n[i]++] = atoi(t);
    gpre = atoi(argv[4 + 2 * K]); gper = atoi(argv[5 + 2 * K]);
    { int k = 0; for (char *t = strtok(argv[6 + 2 * K], ","); t; t = strtok(NULL, ",")) gpat[k++] = atoi(t);
      if (k != gpre + gper) { fprintf(stderr, "pattern length\n"); return 2; } }
    const char *out = argv[7 + 2 * K];
    unsigned char **R = malloc(K * sizeof *R);
    for (int i = 0; i < K; i++) { R[i] = calloc((size_t)(A + 1) * D, 1); if (!R[i]) { fprintf(stderr, "oom\n"); return 3; } }
    for (long a = 0; a <= A; a++)
        for (int i = K - 1; i >= 0; i--) {
            unsigned char *row = R[i] + (size_t)a * D;
            for (long d = 0; d < D; d++) {
                int x = (i == K - 1) ? (g(a) != g(a + d)) : !R[i + 1][(size_t)a * D + d];
                if (!x) { row[d] = 0; continue; }
                int v = 1;
                for (int k = 0; k < n[i] && v; k++) {
                    long s = S[i][k];
                    if (a - s >= 0) { long j = d + s; while (j >= D) j -= Q[i];
                        if (R[i][(size_t)(a - s) * D + j]) v = 0; }
                    if (!v) break;
                    if (d >= s) { if (row[d - s]) v = 0; }
                    else if (a + d - s >= 0) { if (R[i][(size_t)(a + d - s) * D + (s - d)]) v = 0; }
                }
                row[d] = v;
            }
        }
    for (int i = 0; i < K; i++) {
        char fn[1024]; snprintf(fn, sizeof fn, "%s.%d", out, i);
        FILE *f = fopen(fn, "wb"); fwrite(R[i], 1, (size_t)(A + 1) * D, f); fclose(f);
    }
    return 0;
}
