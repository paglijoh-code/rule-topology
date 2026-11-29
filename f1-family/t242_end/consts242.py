"""consts242.py : the linear identities of RESULT.md section 1, checked for n = 11..605.  Johnny Paglino, 2026-11-28.  T242."""
import sys, os
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, "../t228_round"))
import lib228 as L
bad = 0; cnt = 0
for n in range(11, 606, 6):
    N = (n - 1) // 2; h = n + 2; af0, af1, af2 = (L.af_rec(n, k) for k in range(3)); Bd = af1 + (n + 1) * (N + 1); AB = Bd + 5 * N + 3 * h
    cnt += 1
    bad += not (af0 == N + 1 - 2 * h and af1 == (3 * N - 2) * h + 1 and af2 == (7 * N - 3) * h + N + 4 and Bd == (4 * N - 1) * h - N
                and AB == (4 * N + 3) * h + 2 * N - 3 and AB <= (5 * N + 2) * h and 2 * N * h - 1 <= Bd)
print("a_f(0) = N+1-2h, a_f(1) = (3N-2)h+1, a_f(2) = (7N-3)h+N+4, bound = (4N-1)h-N, A_B = (4N+3)h+2N-3 <= (5N+2)h, 2Nh-1 <= bound:",
      "all hold" if not bad else "FAIL", "for", cnt, "values n = 11..605")
