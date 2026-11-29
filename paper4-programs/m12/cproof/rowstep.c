/* rowstep.c (M12 cproof, Johnny Paglino): one row of (R_0) for csim.py, called through ctypes.
   s: m rows x W (row-major, 0/1), rows a-m+1..a; x: exit row a+1; out: row a+1.  Upper reads past W use the
   Q-periodic extension (csim checks the room).  Same rule as rows.c: out(d) = x(d) * prod_k (1 - s(a+1-k, d+k))
   * prod_k (1 - c_k), c_k = out(d-k) if d >= k else the mirror cell s(a+1+d-k, k-d). */
void rowstep(const unsigned char *s, int m, int W, int Q, const int *S, int nS, const unsigned char *x, unsigned char *out) {
    for (int d = 0; d < W; d++) {
        int v = x[d];
        for (int i = 0; i < nS && v; i++) {
            int k = S[i]; int j = d + k;
            while (j >= W) j -= Q;
            if (s[(m - k) * W + j]) v = 0;
            else if (d >= k) { if (out[d - k]) v = 0; }
            else if (s[(m + d - k) * W + (k - d)]) v = 0;
        }
        out[d] = (unsigned char)v;
    }
}
