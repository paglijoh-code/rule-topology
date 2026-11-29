#!/usr/bin/env python3
"""multi.py : T103, test of the single-file hypothesis (SF) and a coarse itinerary on a wall. Johnny Paglino.
Run from the repo root:
  nice .venv/bin/python -I m11/t103_multi/multi.py <wall index> <A> <D> <Q> [W]   > out_multi_<i>.jsonl
Table from m11/t26_farfield/ff.py (read only). Strip(a) = rows a-m+1..a; column d is clean if all m rows have
x(d) = x(d+Q) (as in m11/t81_as/asim.py). E = 1 + last defect of the strip. Clean runs = maximal clean intervals
inside [m, E). A run of clean length L is a stretch of the strip that is Q-periodic over L + Q columns.
Per row: L1 >= ... >= L6 = the six longest clean-run lengths (columns), and their left ends g1..g6.
(SF) says sup L3 < infinity.
Output, one JSON line:
  L<k>_max_per_eighth_Q, L<k>_med_per_eighth_Q : max / median of L_k over each eighth of the rows, in units of Q;
  late_rows_L<k>_gt_xQ : rows of the last half with L_k > x*Q;
  nu_hist_late : histogram over the last half of nu = number of clean runs of length >= W (default max(150, Q/2));
  itin : coarse itinerary of the last 45% of the rows: the run-length code of nu, segments shorter than 40 rows
         merged into the previous one, as [nu, first row, length];
and trace_<i>.npy: every 20th row (a, E, L1..L6, g1..g6)."""
import sys, os, json, time
import numpy as np
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, "..", "t26_farfield"))
import ff
K = 6

def main():
    i, A, D, Q = [int(x) for x in sys.argv[1:5]]
    t0 = time.process_time()
    S, n = ff.walls()[i]; S = sorted(S); m = S[-1]
    W = int(sys.argv[5]) if len(sys.argv) > 5 else max(150, Q // 2)
    R = ff.table(S, n, A, D)
    a0 = 4000; rows = []; Acut = A + 1; nu = []
    for a in range(a0, A + 1):
        cl = ~(R[a - m + 1:a + 1, :D - Q] ^ R[a - m + 1:a + 1, Q:]).any(axis=0)
        nd = np.flatnonzero(~cl); E = int(nd[-1]) + 1 if len(nd) else 0
        if E + 2 * Q + 200 >= D: Acut = a; break
        c = cl[:E].view(np.int8).copy(); c[:m] = 0
        e = np.flatnonzero(np.diff(np.concatenate([[0], c, [0]])))
        g0 = e[0::2]; L = e[1::2] - g0
        o = np.argsort(-L)[:K]
        Ls = list(L[o]) + [0] * (K - len(o)); gs = list(g0[o]) + [0] * (K - len(o))
        rows.append([a, E] + [int(x) for x in Ls] + [int(x) for x in gs]); nu.append(int((L >= W).sum()))
    Z = np.array(rows, dtype=np.int32); N = len(Z); nu = np.array(nu)
    np.save(os.path.join(H, "trace_%d.npy" % i), Z[::20])
    out = dict(i=i, S1=S, n=n, m=m, A=A, D=D, Q=Q, W=W, Acut=Acut, rows=N, E_last=int(Z[-1, 1]))
    cuts = [N * j // 8 for j in range(9)]
    for k in range(K):
        out["L%d_max_per_eighth_Q" % (k + 1)] = [round(float(Z[cuts[j]:cuts[j + 1], 2 + k].max()) / Q, 2) for j in range(8)]
        out["L%d_med_per_eighth_Q" % (k + 1)] = [round(float(np.median(Z[cuts[j]:cuts[j + 1], 2 + k])) / Q, 2) for j in range(8)]
    h = Z[N // 2:]
    out["late_rows"] = len(h)
    for k in (3, 4, 5):
        out["late_rows_L%d_gt_xQ" % k] = {str(x): int((h[:, 1 + k] > x * Q).sum()) for x in (0.5, 1, 2, 3, 5, 8)}
    out["E_max_per_eighth"] = [int(Z[cuts[j]:cuts[j + 1], 1].max()) for j in range(8)]
    out["nu_hist_late"] = np.bincount(nu[N // 2:]).tolist()
    s = N * 55 // 100; seg = []
    for j in range(s, N):
        if seg and seg[-1][0] == int(nu[j]): seg[-1][2] += 1
        else: seg.append([int(nu[j]), int(Z[j, 0]), 1])
    mer = []
    for x in seg:
        if mer and (x[2] < 40 or mer[-1][0] == x[0]): mer[-1][2] += x[2]
        else: mer.append(list(x))
    out["itin"] = mer
    out["cpu"] = round(time.process_time() - t0, 1)
    print(json.dumps(out))

if __name__ == "__main__":
    main()
