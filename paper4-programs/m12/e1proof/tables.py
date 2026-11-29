"""E1 tables by game semantics (same DP as bfchain), small N, for hand analysis."""
import numpy as np
S0, S1 = (1,3,4,5,6), (1,4)
g = lambda x: (x % 8) // 2
def tables(N):
    P2 = np.array([[g(a) == g(b) for b in range(N)] for a in range(N)], bool)
    def phi(S, X):
        P = np.zeros((N, N), bool)
        for a in range(N):
            for b in range(N):
                if X[a, b]: continue
                if any(s <= a and P[a-s, b] for s in S) or any(s <= b and P[a, b-s] for s in S): continue
                P[a, b] = True
        return P
    P1 = phi(S1, P2); P0 = phi(S0, P1)
    return P2, P1, P0
if __name__ == "__main__":
    P2, P1, P0 = tables(64)
    print("P1 rows 0..23, cols 0..47")
    for a in range(24): print("%2d " % a + "".join("#" if x else "." for x in P1[a, :48]))
    # periodicity of P1
    P2b, P1b, _ = tables(200) if False else (None, None, None)
