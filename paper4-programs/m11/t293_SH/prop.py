"""prop.py : sound unit propagation of the bulk rule on a space-time box (NOTES.md s2).
Cells: rows 0..NR-1 (row r = table row a0+r), columns d in [dlo, dhi). Value -1 unknown, 0, 1.
Forced cells (the hypothesis) get the phase value P(a,d). The rule x = [n not| d] * prod_reads (1 - read) is imposed
at every cell of 'rule' columns; reads outside the box are unknown forever. Propagation rules (each valid for every
completion): F0 illegal -> 0; F1 a read = 1 -> 0; F2 legal and all reads 0 -> 1; B1 x = 1 -> all reads 0;
B2 x = 0, legal, no read = 1, exactly one read unknown -> that read = 1. Iterate to a fixpoint.
Returns the value array and a contradiction flag (no trajectory satisfies the hypothesis: vacuous)."""
import numpy as np
def P_of(pat, a0, Q):
    tau = len(pat)
    def P(a, d):  # vectorised: a, d integer arrays
        return pat[(a - a0) % tau, d % Q]
    return P
def propagate(S, n, NR, dlo, dhi, forced, Pval, rulemask, maxit=100000):
    """forced, rulemask: bool arrays (NR, W). Pval: phase values (NR, W)."""
    W = dhi - dlo
    V = np.full((NR, W), -1, dtype=np.int8); V[forced] = Pval[forced]
    d = np.arange(dlo, dhi); legal = np.broadcast_to((d % n) != 0, (NR, W))
    # F0
    newz = rulemask & ~legal & (V == -1); V[newz] = 0
    if (rulemask & ~legal & (V == 1)).any(): return V, True, 0
    pad = max(S)
    reads = [(-s, s) for s in S] + [(0, -s) for s in S]       # (row offset, col offset)
    it = 0
    while True:
        it += 1
        Vp = np.full((NR + 2 * pad, W + 2 * pad), -1, dtype=np.int8); Vp[pad:pad + NR, pad:pad + W] = V
        R = [Vp[pad + dr:pad + dr + NR, pad + dc:pad + dc + W] for dr, dc in reads]
        ones = sum((x == 1).astype(np.int16) for x in R); unk = sum((x == -1).astype(np.int16) for x in R)
        ch = False; contra = False
        # F1, F2
        f1 = rulemask & (ones > 0)
        if (f1 & (V == 1)).any(): contra = True
        f2 = rulemask & legal & (ones == 0) & (unk == 0)
        if (f2 & (V == 0)).any(): contra = True
        if contra: return V, True, it
        set0 = f1 & (V == -1); set1 = f2 & (V == -1)
        # B1 / B2 targets
        b1 = rulemask & (V == 1)                                 # all reads must be 0
        b2 = rulemask & legal & (V == 0) & (ones == 0) & (unk == 1)  # the unknown read must be 1
        Z = np.zeros((NR + 2 * pad, W + 2 * pad), dtype=bool); O = np.zeros_like(Z)
        for (dr, dc), x in zip(reads, R):
            sl = (slice(pad + dr, pad + dr + NR), slice(pad + dc, pad + dc + W))
            Z[sl] |= b1 & (x == -1); O[sl] |= b2 & (x == -1)
        Zi = Z[pad:pad + NR, pad:pad + W]; Oi = O[pad:pad + NR, pad:pad + W]
        if (Zi & Oi).any() or (Zi & (V == 1)).any() or (Oi & (V == 0)).any(): return V, True, it
        if (set0 & Oi).any() or (set1 & Zi).any(): return V, True, it
        upd0 = (set0 | Zi) & (V == -1); upd1 = (set1 | Oi) & (V == -1)
        if not upd0.any() and not upd1.any(): return V, False, it
        V[upd0] = 0; V[upd1] = 1
        if it >= maxit: return V, False, it
