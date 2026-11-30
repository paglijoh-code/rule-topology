"""lp271.py : lp44 (T44, imported unchanged) plus a sound resolver for the leaves that lp44's coordinate branch-and-bound
reports as failing only because it hit its depth cap (BBMAX) on a region with rational but (possibly) no integer points.
A reported failing region R (a conjunction of linear atoms on which the property fails at every point) is shown to contain
no integer point by branching on integer directions v (unit vectors and e_l + c e_m, |c| <= CMAX):  every integer z has
v.z <= floor(v.w) or v.z >= floor(v.w)+1, and a side is dropped only when lp44.reach certifies (Farkas, re-checked) that it
has no rational point.  A direction with both sides empty closes the region; else a one-sided cut (the region shrinks); else a two-way split.
A region whose LP witness is integral is a genuine counterexample and is returned as such."""
import os, sys
from fractions import Fraction
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, "..", "t44_F1table"))
import lp44
CMAX = 6; DEPTH = 60
RSTAT = {"regions": 0, "resolved": 0, "cuts": 0, "splits": 0}
def dirs(NV):
    D = []
    for l in range(NV):
        v = [0] * NV; v[l] = 1; D.append(tuple(v))
    for l in range(NV):
        for m in range(NV):
            if m == l: continue
            for c in range(-CMAX, CMAX + 1):
                if c == 0 or (c > 0 and m < l): continue   # e_l + c e_m; positive pairs once
                v = [0] * NV; v[l] = 1; v[m] = c; D.append(tuple(v))
    return D
def int_empty(cons, wit, depth=0):
    """True if the region has no integer point (sound); returns the integral point if one is found; None if undecided."""
    NV = len(wit)
    if all(v.denominator == 1 for v in wit): return tuple(wit)
    if depth > DEPTH: return None
    split = None; one = None
    for v in dirs(NV):                                    # first pass: a direction with both sides empty closes the region
        x = sum(a * b for a, b in zip(v, wit))
        if x.denominator == 1: continue
        fl = x.numerator // x.denominator
        lo = (fl,) + tuple(-a for a in v)                 # fl - v.z >= 0
        hi = (-(fl + 1),) + tuple(v)                      # v.z - fl - 1 >= 0
        pl = lp44.reach(cons, wit, lo); ph = lp44.reach(cons, wit, hi)
        if pl is None and ph is None: RSTAT["cuts"] += 1; return True
        if (pl is None or ph is None) and one is None: one = (hi, ph) if pl is None else (lo, pl)
        if pl is not None and ph is not None and split is None: split = (lo, pl, hi, ph)
    if one is not None:                                   # a one-sided cut: the region shrinks, no integer point lost
        RSTAT["cuts"] += 1
        return int_empty(cons + [one[0]], one[1], depth + 1)
    RSTAT["splits"] += 1
    lo, pl, hi, ph = split
    r1 = int_empty(cons + [lo], pl, depth + 1)
    if r1 is not True: return r1
    return int_empty(cons + [hi], ph, depth + 1)
def prove(prop, cons0, NV, bbmax=25):
    """lp44.prove, then every reported failing region must be integer-empty.  Returns (verdict, real_fails, seconds)."""
    lp44.BBMAX = bbmax
    res, fails, dt = lp44.prove(prop, cons0, NV)
    real = []
    for cs, wit in fails:
        RSTAT["regions"] += 1
        r = int_empty(list(cs), wit)
        if r is True: RSTAT["resolved"] += 1
        else: real.append((cs, r if r is not None else wit, "integer point" if r is not None else "undecided"))
    return ("OK" if not real else "FAIL(%d)" % len(real)), real, dt
