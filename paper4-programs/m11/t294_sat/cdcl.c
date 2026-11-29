/* cdcl.c : small exact CDCL SAT solver (2 watched literals, 1UIP learning, VSIDS heap, phase saving, Luby restarts).
   stdin: little-endian int32: nvars, conflict_limit, then DIMACS-signed literals, clauses ended by 0, until EOF.
   stdout: "SAT\n<model as 0/1 chars, var 1..n>" | "UNSAT" | "UNDECIDED". */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef struct { int n, cap, *lit; } Cl;   /* literal index: 2*(v-1) + (neg) */
static int nv; static Cl **cls; static int ncl, capcl;
static int **W, *Wn, *Wc;                   /* watch lists of clause ids */
static signed char *val; static int *lvl, *reason, *trail, tl, qh, *tlim, nlim;
static double *act, inc = 1.0; static int *heap, *hpos, hn; static signed char *phase; static char *seen;
#define VAR(l) ((l) >> 1)
#define NEG(l) ((l) ^ 1)
static int litval(int l) { int v = val[VAR(l)]; return v == 0 ? 0 : ((l & 1) ? -v : v); }
static void wadd(int l, int c) { if (Wn[l] == Wc[l]) { Wc[l] = Wc[l] ? 2 * Wc[l] : 4; W[l] = realloc(W[l], Wc[l] * sizeof(int)); } W[l][Wn[l]++] = c; }
static int hless(int a, int b) { return act[a] > act[b]; }
static void hup(int i) { int x = heap[i]; while (i > 0) { int p = (i - 1) / 2; if (!hless(x, heap[p])) break; heap[i] = heap[p]; hpos[heap[i]] = i; i = p; } heap[i] = x; hpos[x] = i; }
static void hdown(int i) { int x = heap[i]; for (;;) { int c = 2 * i + 1; if (c >= hn) break; if (c + 1 < hn && hless(heap[c + 1], heap[c])) c++; if (!hless(heap[c], x)) break; heap[i] = heap[c]; hpos[heap[i]] = i; i = c; } heap[i] = x; hpos[x] = i; }
static void hins(int v) { if (hpos[v] >= 0) return; heap[hn] = v; hpos[v] = hn; hn++; hup(hn - 1); }
static int hpop(void) { int x = heap[0]; hn--; hpos[x] = -1; if (hn) { heap[0] = heap[hn]; hpos[heap[0]] = 0; hdown(0); } return x; }
static void bump(int v) { if ((act[v] += inc) > 1e100) { for (int i = 0; i < nv; i++) act[i] *= 1e-100; inc *= 1e-100; } if (hpos[v] >= 0) hup(hpos[v]); }
static void assign(int l, int r) { int v = VAR(l); val[v] = (l & 1) ? -1 : 1; lvl[v] = nlim; reason[v] = r; trail[tl++] = l; }
static int propagate(void) {
  while (qh < tl) {
    int p = trail[qh++], fl = NEG(p); int *ws = W[fl]; int n = Wn[fl], j = 0, i;
    for (i = 0; i < n; i++) {
      int c = ws[i]; Cl *C = cls[c]; int *L = C->lit;
      if (L[0] == fl) { L[0] = L[1]; L[1] = fl; }
      if (litval(L[0]) > 0) { ws[j++] = c; continue; }
      int k, found = 0;
      for (k = 2; k < C->n; k++) if (litval(L[k]) >= 0) { int t = L[k]; L[k] = fl; L[1] = t; wadd(t, c); found = 1; break; }
      if (found) { ws = W[fl]; continue; }
      ws[j++] = c;
      if (litval(L[0]) < 0) { for (i++; i < n; i++) ws[j++] = ws[i]; Wn[fl] = j; qh = tl; return c; }
      assign(L[0], c);
    }
    Wn[fl] = j;
  }
  return -1;
}
static void cancel(int to) { while (nlim > to) { int lim = tlim[--nlim]; while (tl > lim) { int l = trail[--tl], v = VAR(l); phase[v] = val[v]; val[v] = 0; hins(v); } } qh = tl; }
static int newcl(int *lits, int n) { if (ncl == capcl) { capcl = capcl ? 2 * capcl : 1024; cls = realloc(cls, capcl * sizeof(Cl *)); }
  Cl *C = malloc(sizeof(Cl)); C->n = n; C->cap = n; C->lit = malloc(n * sizeof(int)); memcpy(C->lit, lits, n * sizeof(int)); cls[ncl] = C; if (n >= 2) { wadd(C->lit[0], ncl); wadd(C->lit[1], ncl); } return ncl++; }
static long luby(long i) { long k = 1; while ((1L << k) - 1 < i + 1) k++; while (1) { if ((1L << k) - 1 == i + 1) return 1L << (k - 1); i -= (1L << (k - 1)) - 1; k = 1; while ((1L << k) - 1 < i + 1) k++; } }
int main(void) {
  int32_t hd[2]; if (fread(hd, 4, 2, stdin) != 2) return 2; nv = hd[0]; long climit = hd[1];
  int nl2 = 2 * nv; W = calloc(nl2, sizeof(int *)); Wn = calloc(nl2, sizeof(int)); Wc = calloc(nl2, sizeof(int));
  val = calloc(nv, 1); lvl = calloc(nv, sizeof(int)); reason = malloc(nv * sizeof(int)); trail = malloc(nv * sizeof(int)); tlim = malloc((nv + 2) * sizeof(int));
  act = calloc(nv, sizeof(double)); heap = malloc(nv * sizeof(int)); hpos = malloc(nv * sizeof(int)); phase = calloc(nv, 1); seen = calloc(nv, 1);
  for (int i = 0; i < nv; i++) { hpos[i] = -1; hins(i); phase[i] = -1; }
  int32_t *buf = NULL; size_t bn = 0, bc = 0; int32_t tmp[65536]; size_t r;
  while ((r = fread(tmp, 4, 65536, stdin)) > 0) { if (bn + r > bc) { bc = (bn + r) * 2; buf = realloc(buf, bc * 4); } memcpy(buf + bn, tmp, r * 4); bn += r; }
  int lits[4096], nl = 0; int unsat = 0;
  for (size_t i = 0; i < bn; i++) {
    int x = buf[i];
    if (x) { lits[nl++] = x > 0 ? 2 * (x - 1) : 2 * (-x - 1) + 1; continue; }
    /* clause end: dedupe, tautology check */
    int m = 0, taut = 0; for (int a = 0; a < nl; a++) { int dup = 0; for (int b = 0; b < m; b++) { if (lits[b] == lits[a]) dup = 1; if (lits[b] == NEG(lits[a])) taut = 1; } if (!dup) lits[m++] = lits[a]; }
    nl = 0; if (taut) continue;
    if (m == 0) { unsat = 1; break; }
    if (m == 1) { int l = lits[0]; if (litval(l) < 0) { unsat = 1; break; } if (litval(l) == 0) assign(l, -1); continue; }
    newcl(lits, m);
  }
  free(buf);
  if (!unsat && propagate() >= 0) unsat = 1;
  if (unsat) { puts("UNSAT"); return 0; }
  long confl = 0, restarts = 0, nextr = 100 * luby(0); long sinceR = 0; int *learnt = malloc((nv + 2) * sizeof(int));
  for (;;) {
    int c = propagate();
    if (c >= 0) {
      confl++; sinceR++; if (nlim == 0) { puts("UNSAT"); return 0; }
      if (climit > 0 && confl > climit) { puts("UNDECIDED"); return 0; }
      int ln = 1, pathc = 0, p = -1, idx = tl - 1; int cc = c;
      do {
        Cl *C = cls[cc];
        for (int k = (p < 0 ? 0 : 1); k < C->n; k++) { int q = C->lit[k], v = VAR(q);
          if (!seen[v] && lvl[v] > 0) { seen[v] = 1; bump(v); if (lvl[v] >= nlim) pathc++; else learnt[ln++] = q; } }
        while (!seen[VAR(trail[idx])]) idx--;
        p = trail[idx]; idx--; cc = reason[VAR(p)]; seen[VAR(p)] = 0; pathc--;
        if (pathc > 0 && cls[cc]->lit[0] != p) { Cl *C2 = cls[cc]; for (int k = 1; k < C2->n; k++) if (C2->lit[k] == p) { C2->lit[k] = C2->lit[0]; C2->lit[0] = p; break; } }
      } while (pathc > 0);
      learnt[0] = NEG(p);
      int bt = 0, bi = 1; for (int k = 1; k < ln; k++) if (lvl[VAR(learnt[k])] > bt) { bt = lvl[VAR(learnt[k])]; bi = k; }
      if (ln > 1) { int t = learnt[1]; learnt[1] = learnt[bi]; learnt[bi] = t; }
      for (int k = 1; k < ln; k++) seen[VAR(learnt[k])] = 0;
      cancel(bt); int id = -1; if (ln > 1) id = newcl(learnt, ln); assign(learnt[0], id);
      inc *= 1.0 / 0.95;
      if (sinceR >= nextr) { restarts++; sinceR = 0; nextr = 100 * luby(restarts); cancel(0); }
    } else {
      int v = -1; while (hn) { int x = heap[0]; if (val[x] == 0) { v = x; break; } hpop(); }
      if (v < 0) { fputs("", stderr); puts("SAT"); for (int i = 0; i < nv; i++) putchar(val[i] > 0 ? '1' : '0'); putchar('\n'); return 0; }
      tlim[nlim++] = tl; assign(2 * v + (phase[v] > 0 ? 0 : 1), -1);
    }
  }
}
