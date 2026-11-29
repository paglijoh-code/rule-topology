"""tree235.py : run base235's case split (lp44's search, same branching) and return it as an explicit tree.
The search below is lp44.search with the tree recorded; prop, base cases and the prover primitives are base235's / lp44's."""
import sys, os, time
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, "../../t235_corner")); sys.path.insert(0, os.path.join(H, "../../t44_F1table"))
import lp44, base235
from lp44 import Sym, Split, neg, norm

def tsearch(prop, cons, known, wit):
    lp44.STAT["nodes"] += 1
    o = Sym(cons, known, wit)
    try: ok = prop(o)
    except Split as sp:
        L = sp.atom; wt, wf = sp.wit; cons = o.cons
        k1 = dict(known); k1[L] = True; t1 = tsearch(prop, cons + [L], k1, wt)
        k2 = known; k2[L] = False; t2 = tsearch(prop, cons + [neg(L)], k2, wf)
        return ("split", L, t1, t2)
    if not ok: raise AssertionError("failing leaf (lp44 would branch-and-bound here); not handled by the generator")
    lp44.STAT["leaves"] += 1
    return ("leaf", dict(o.known))

def case_tree(cls, al, be, rho):
    base, cons0 = base235.base_case(cls, al, be, rho)
    for k in lp44.STAT: lp44.STAT[k] = 0
    tight = []
    for L0 in cons0:
        Lt, triv = norm(L0)
        if Lt is None:
            if not triv: return base, cons0, None
        else: tight.append(Lt)
    p = lp44.initial_point(tight, base235.NV)
    if p is None: return base, cons0, None
    t = tsearch(base235.rule(*base), list(tight), {}, p)
    return base, cons0, t

def nleaves(t): return 0 if t is None else (1 if t[0] == "leaf" else nleaves(t[2]) + nleaves(t[3]))

if __name__ == "__main__":
    tot = 0; certs = 0; t0 = time.process_time()
    for c in base235.cases():
        base, cons, t = case_tree(*c); k = nleaves(t); tot += k; certs += lp44.STAT["cert"]
        print(c, k, lp44.STAT["cert"])
    print("leaves", tot, "certs", certs, "%.1fs" % (time.process_time() - t0))
