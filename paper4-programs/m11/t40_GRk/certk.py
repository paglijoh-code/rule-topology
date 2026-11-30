"""certk.py KEY [full] : checks the k-trip certificate (GRK.md section 2, conditions R1-R9 of Theorem G-R_k) for a
one-front wall whose boundary tile repeats after k round trips, on the exact F-continuation Z (m11/t21_glue/zgen.py,
imported, not edited). KEY names m11/t40_GRk/params/KEY.json (written by findk.py or by hand).
Every check is an exact cell-by-cell equality on a bounded window of Z, or integer / rational arithmetic.
With k = 1 the conditions are those of m11/t21_glue/cert.py (GLUE.md section R); cert.py is not edited or run here.
Differences from cert.py, besides the index i = 0..k-1 on every piece:
  - masks are built per piece on the piece's own rows (memory: no full-window integer arrays);
  - no d-bounded piece may touch the last window column (glueR2 review, issue 3);
  - the RESULT line says whether R5 was checked (glueR2 review, issue 4);
  - R6 has one new inequality per tent, E_{i+1} >= E_i (used for R8_k).
Run from the repo root:  nice .venv/bin/python -I m11/t40_GRk/certk.py 1,2,5,8,12_12
"full" keeps the parameter file's own window (room for the prediction lines); default is the lean window.
Author: Johnny Paglino (track T40 of M11)."""
import sys, math, json, os
import numpy as np
from fractions import Fraction as Fr
sys.path.insert(0, "m11/t21_glue")
from zgen import gen

HERE = "m11/t40_GRk"


def lean(C):
    """cut the window of C to what the certificate needs: rows up to the edge tile of trip k, columns up to the
    held end. Returns a new dict."""
    C = dict(C); S = C["S"]; m = max(S); k = C["k"]
    sk = skeleton(C)
    per = max([s[0] for s in C["so"]] + [s[0] for s in C["si"]] + list(C["tauB"]) + list(C["tauE"]))
    C["Uk"] = max(C["Uk"], C["beta"][0] - C["hb"] - m - per - 20)
    C["Ue"] = min(C["Ue"], math.ceil(sk["eps"][k] + C["he"] + m + per + 30))
    C["W"] = min(C["W"], C.get("Wlean", C["W"]))
    C["ustar"] = max(3300, 2 * (1000 + C["q"]) + 1200 + C["p"] + 2, C["W"] + 2)
    return C


def skeleton(C):
    """exact skeleton of the k-trip atlas (GRK.md 2.1). Trips r = 0..k; tent index i = r mod k."""
    k = C["k"]; B = C["B"]
    so = [tuple(x) for x in C["so"]]; si = [tuple(x) for x in C["si"]]
    if not (len(so) == k and len(si) == k and len(C["beta"]) == k + 1): raise WinErr("parameter shapes: need k steps and k+1 beta values")
    Ko = [Fr(B, s[1]) for s in so]; Ki = [Fr(B, s[1]) for s in si]
    vo = [Fr(s[1], s[0]) for s in so]; vi = [Fr(s[1], s[0]) for s in si]
    th = [Ko[i] * so[i][0] + Ki[i] * si[i][0] for i in range(k)]                        # theta_i
    the = [Ki[i] * si[i][0] + Ko[(i + 1) % k] * so[(i + 1) % k][0] for i in range(k)]   # theta^e_i
    Th = sum(th)
    beta = list(C["beta"]); T0 = beta[k] - beta[0]
    beta.append(beta[1] + T0 + th[0])                                                  # beta_{k+1} (rational if K is not integer)
    T = [T0 + sum(th[:i]) for i in range(k)]
    eps = []; E = []
    for r in range(k + 1):
        i = r % k
        e = (vo[i] * beta[r] + vi[i] * beta[r + 1]) / (vo[i] + vi[i]); eps.append(e); E.append(vo[i] * (e - beta[r]))
    te = [(T[i] + Ko[i] * so[i][0], B) for i in range(k)]
    return dict(k=k, B=B, so=so, si=si, Ko=Ko, Ki=Ki, vo=vo, vi=vi, th=th, the=the, Th=Th, beta=beta, T0=T0, T=T, eps=eps, E=E, te=te)


class WinErr(Exception): pass


def check(C, G=None, out=print, pred=True):
    """returns (ok, fails, info); a window violation is printed as a FAIL line, not raised."""
    fl = []
    try: return _check(C, G, out, pred, fl)
    except WinErr as e:
        out("FAIL window access: %s" % e); out("RESULT: SOME CONDITION FAILS (window)"); return False, fl + ["window access"], {}


def _check(C, G, out, pred, fails):
    """G: optional pre-built zgen.gen result whose window contains C's (tuning only)."""
    S = C["S"]; n = C["n"]; m = max(S); W = C["W"]; Uk = C["Uk"]; Ue = C["Ue"]; k = C["k"]; q = C["q"]; p = C["p"]
    if G is None: G = gen(S, n, q, p, C["a1"], C["ustar"], W, Uk, Ue)
    Zfull = G["Z"]; Z0 = G["Ukeep"]; Ff = G["Ff"]
    info = {}
    if not (Z0 <= Uk and Ue <= G["Uend"] and W <= Zfull.shape[1]): raise WinErr("generated window does not contain the certificate window")

    def rep(name, cond, extra=""):
        if not cond: fails.append(name)
        out(("PASS " if cond else "FAIL ") + name + (" | " + extra if extra else ""))

    out("wall S %s n %d k %d | Z window u in [%d,%d], d < %d | Lemma C check-strip violations: %d" % (S, n, k, Uk, Ue, W, G["viol"]))
    rep("R1 held-column check (Lemma C check strip): 0 violations, so the window is the exact F-continuation", G["viol"] == 0, "%d violations" % G["viol"])
    # ---- R5 anchoring, as in cert.py
    _key = "S %s n %d q %d p %d a1 %d |" % (S, n, q, p, C["a1"]); _sf = "m11/t21_glue/strip_all.txt"
    _ln = [l for l in open(_sf) if l.startswith(_key)] if os.path.exists(_sf) else []
    r5 = "EXTERNAL (no strip line)"
    if _ln:
        lam0 = int(_ln[-1].split("lam0 =")[1].split(":")[0]); g2 = _ln[-1].strip().endswith(": True")
        c5 = g2 and C["a1"] >= m and C["ustar"] >= 2 * C["a1"] + lam0 + 2 * m
        rep("R5 anchoring: strip (G2) certified with lam0 = %d; a1 = %d >= m = %d; u* = %d >= 2a1 + lam0 + 2m = %d" % (lam0, C["a1"], m, C["ustar"], 2 * C["a1"] + lam0 + 2 * m), c5)
        r5 = "checked"
    else: out("NOTE R5 not checked here: no line for this game in strip_all.txt; R5 stays an external hypothesis")
    # ---- skeleton
    sk = skeleton(C); B = sk["B"]; so = sk["so"]; si = sk["si"]; Ko = sk["Ko"]; Ki = sk["Ki"]; vo = sk["vo"]; vi = sk["vi"]
    th = sk["th"]; the = sk["the"]; Th = sk["Th"]; beta = sk["beta"]; T0 = sk["T0"]; T = sk["T"]; eps = sk["eps"]; E = sk["E"]; te = sk["te"]
    tauB = list(C["tauB"]); tauE = list(C["tauE"]); PA = C["PA"]; PD = C["PD"]
    om, rb, re_, hb, he, wb, we = [C[x] for x in ("om", "rb", "re", "hb", "he", "wb", "we")]; lo = om - 4 * m
    Kint = all(x.denominator == 1 and x >= 0 for x in Ko + Ki)
    out("skeleton: beta %s | eps %s | E %s | T_i %s | theta_i %s | theta^e_i %s | K_o %s K_i %s | B %d Theta %s" % (
        beta, [round(float(x), 2) for x in eps], [round(float(x), 2) for x in E], T, [str(x) for x in th], [str(x) for x in the],
        [str(x) for x in Ko], [str(x) for x in Ki], B, Th))
    rep("R7a lattice: T_0 even; n | sigma, tau = sigma (mod 2) for every step; K_{o,i}, K_{i,i} integers >= 0 with K sigma = B for every tent; n | B",
        T0 % 2 == 0 and Kint and B % n == 0 and all(s[1] % n == 0 and (s[0] - s[1]) % 2 == 0 and s[1] > 0 and s[0] > 0 for s in so + si))
    if not Kint:
        out("RESULT: SOME CONDITION FAILS (K not integral; nothing else checked)"); return False, fails, info
    Ko = [int(x) for x in Ko]; Ki = [int(x) for x in Ki]; th = [int(x) for x in th]; the = [int(x) for x in the]; Th = int(Th)
    T = [int(x) for x in T]; te = [(int(a), b) for a, b in te]; beta[k + 1] = int(beta[k + 1])
    rep("skeleton identity eps_k = eps_0 + T_0 + K_{o,0} tau_{o,0}, E_k = E_0 + B (GRK 2.1)", eps[k] == eps[0] + T0 + Ko[0] * so[0][0] and E[k] == E[0] + B)
    if "pin" in C:
        pn = C["pin"]
        rep("pin: beta_0 = %s and apex heights E_0..E_k equal the recorded values (certificate artefacts, not measurements)" % pn["beta0"],
            beta[0] == pn["beta0"] and [str(x) for x in E] == pn["E"], "E %s" % [str(x) for x in E])
    rep("R7b rest periods: tau_{B,i} | theta_i and tau_{E,i} | theta^e_i, all even (per tent)",
        all(th[i] % tauB[i] == 0 and the[i] % tauE[i] == 0 and tauB[i] % 2 == 0 and tauE[i] % 2 == 0 for i in range(k)),
        "theta %s tauB %s ; theta^e %s tauE %s" % (th, tauB, the, tauE))
    rep("R7e periods in L: PA, PD even, n | PD, n | p", PA % 2 == 0 and PD % 2 == 0 and PD % n == 0 and p % n == 0)
    # ---- R6 geometry
    vmin = min(vo + vi); vmax = max(vo + vi)
    g = [("omega>=4m+1", om >= 4 * m + 1), ("v r_b>=omega+m", vmin * rb >= om + m), ("r_b+m<=h_b", rb + m <= hb), ("r_e+m<=h_e", re_ + m <= he),
         ("v r_e>4m", vmin * re_ > 4 * m), ("v h_b>=2omega", vmin * hb >= 2 * om), ("v h_e>=2omega", vmin * he >= 2 * om),
         ("w_b>=vmax h_b+omega", wb >= vmax * hb + om), ("w_e>=vmax h_e+omega", we >= vmax * he + om), ("vmax<1", vmax < 1), ("T_0>0", T0 > 0), ("B<T_0", B < T0)]
    for i in range(k):
        g += [("i%d eps-h_e+m>=beta+h_b" % i, eps[i] - he + m >= beta[i] + hb), ("i%d beta'-h_b+m>=eps+h_e" % i, beta[i + 1] - hb + m >= eps[i] + he),
              ("i%d E>=w_b+w_e+2m" % i, E[i] >= wb + we + 2 * m),
              ("i%d out strip >= tau_o+m" % i, (eps[i] - re_) - (beta[i] + rb) >= so[i][0] + m), ("i%d in strip >= tau_i+m" % i, (beta[i + 1] - rb) - (eps[i] + re_) >= si[i][0] + m),
              ("i%d SB >= tau_B+m" % i, (beta[i + 1] - rb) - (beta[i] + rb) >= tauB[i] + m), ("i%d SE >= tau_E+m" % i, (eps[i + 1] - re_) - (eps[i] + re_) >= tauE[i] + m),
              ("i%d out flight between tiles >= tau_o+m" % i, (eps[i] - he) - (beta[i] + hb) >= so[i][0] + m),
              ("i%d in flight between tiles >= tau_i+m" % i, (beta[i + 1] - hb) - (eps[i] + he) >= si[i][0] + m),
              ("i%d base overlap holds tau_B" % i, beta[i + 1] - beta[i] - 2 * hb >= tauB[i]), ("i%d base overlap holds tau_E" % i, eps[i + 1] - eps[i] - 2 * he >= tauE[i]),
              ("i%d E_{i+1}>=E_i" % i, E[i + 1] >= E[i])]
    rep("R6 geometry inequalities (%d = 12 + 12k)" % len(g), all(c for _, c in g), str([nm for nm, c in g if not c]))
    if not all(c for _, c in g):
        out("RESULT: SOME CONDITION FAILS (geometry; table checks skipped)"); return False, fails, info

    # ---- window access and pieces (integer arithmetic; rational bounds via ceil / floor)
    def Zr(ua, ub):
        if not (Uk <= ua and ub <= Ue and ua <= ub): raise WinErr("rows %d..%d leave the certificate window %d..%d" % (ua, ub, Uk, Ue))
        return Zfull[ua - Z0:ub - Z0 + 1, :W]
    DD = np.arange(W)[None, :]
    def grid(ua, ub): return np.arange(ua, ub + 1)[:, None]
    def full(mk, U): return np.broadcast_to(mk, (U.shape[0], W)).copy()
    def ge(x, fr): fr = Fr(fr); return x * fr.denominator >= fr.numerator
    def le(x, fr): fr = Fr(fr); return x * fr.denominator <= fr.numerator
    c_, f_ = math.ceil, math.floor
    def oline_band(r, w_):   # |d - o_r(u)| <= w_
        t, s = so[r % k]; return lambda U: np.abs(DD * t - s * (U - beta[r])) <= w_ * t
    def iline_band(r, w_):
        t, s = si[r % k]; return lambda U: np.abs(DD * t - s * (beta[r + 1] - U)) <= w_ * t
    # piece = (ulo, uhi, f(U) -> mask, d-bounded?)
    def Bb(r): return (beta[r] - hb, beta[r] + hb, lambda U: full(DD <= wb, U), True)
    def Be(r, dmax=None): return (c_(eps[r] - he), f_(eps[r] + he), lambda U: full(ge(DD, E[r] - we) & ((DD < dmax) if dmax is not None else True), U), False)
    def Os(r): return (c_(Fr(beta[r] + rb)), f_(eps[r] - re_), lambda U: full(oline_band(r, om)(U), U), True)
    def Is(r): return (c_(eps[r] + re_), f_(Fr(beta[r + 1] - rb)), lambda U: full(iline_band(r, om)(U), U), True)
    def SB(r): return (beta[r] + rb, beta[r + 1] - rb, lambda U: full(DD <= om, U), True)
    def SE(r): return (c_(eps[r] + re_), f_(eps[r + 1] - re_), lambda U: full(ge(DD, E[r + 1] - om), U), False)
    def QL(r):
        (to, so_), (ti, si_) = so[r % k], si[r % k]
        return (beta[r], beta[r + 1], lambda U: full((DD >= lo) & ((DD + lo) * to <= so_ * (U - beta[r])) & ((DD + lo) * ti <= si_ * (beta[r + 1] - U)), U), True)
    def QR(r):
        (ti, si_), (to, so_) = si[r % k], so[(r + 1) % k]
        return (c_(eps[r]), f_(eps[r + 1]), lambda U: full(((DD - lo) * ti >= si_ * (beta[r + 1] - U)) & ((DD - lo) * to >= so_ * (U - beta[r + 1])) & le(DD, E[r + 1] - lo), U), True)
    def mask(pc):
        ua, ub, f, _ = pc; return f(grid(ua, ub))
    def inv(pc, v):
        """cells c with c, c - v in the piece and Z(c) != Z(c - v): (bad, tested)"""
        ua, ub, f, _ = pc; tau, sig = v; mk = mask(pc); Zz = Zr(ua, ub)
        if tau >= mk.shape[0]: return 0, 0
        if sig >= 0: cur = (slice(tau, None), slice(sig, None)); prv = (slice(None, -tau), slice(None, W - sig))
        else: cur = (slice(tau, None), slice(None, W + sig)); prv = (slice(None, -tau), slice(-sig, None))
        both = mk[cur] & mk[prv]
        return int((both & (Zz[cur] != Zz[prv])).sum()), int(both.sum())
    def transl(pc, v):
        """cells c of the piece with Z(c + v) != Z(c): (bad, cells of the piece); v = (tau, sig), sig >= 0"""
        ua, ub, f, _ = pc; tau, sig = v; mk = mask(pc)
        if sig > 0 and mk[:, W - sig:].any(): raise WinErr("piece + v leaves the window in d")
        A = Zr(ua, ub); Bz = Zr(ua + tau, ub + tau)
        return int((mk[:, :W - sig] & (A[:, :W - sig] != Bz[:, sig:])).sum()), int(mk.sum())
    # ---- every piece inside the window (rows), no d-bounded piece touching the last column
    pieces = []
    for r in range(k): pieces += [("B_b,%d" % r, Bb(r)), ("B_e,%d" % r, Be(r)), ("O_%d" % r, Os(r)), ("I_%d" % r, Is(r)), ("SB_%d" % r, SB(r)), ("SE_%d" % r, SE(r)), ("QL_%d" % r, QL(r)), ("QR_%d" % r, QR(r))]
    pieces += [("B_b,%d" % k, Bb(k)), ("B_e,%d" % k, Be(k)), ("O_%d" % k, Os(k))]
    permax = max([s[0] for s in so + si] + tauB + tauE)
    okw = True; cells = 0
    for nm, pc in pieces:
        ua, ub, f, bounded = pc
        if not (ua - m - permax >= Uk and ub <= Ue and ua <= ub): okw = False; out("  piece %s rows %d..%d not inside the window with margin" % (nm, ua, ub)); continue
        mk = mask(pc); cells += int(mk.sum())
        if not mk.any(): okw = False; out("  piece %s is empty" % nm)
        if bounded and mk[:, W - 1].any(): okw = False; out("  d-bounded piece %s touches the last window column" % nm)
    rep("window: all %d pieces of trips 0..%d (and B_b, B_e, O of trip %d) non-empty, inside the window rows, d-bounded ones clear of column W-1" % (len(pieces), k - 1, k), okw, "%d piece cells" % cells)
    if not okw:
        out("RESULT: SOME CONDITION FAILS (window)"); return False, fails, info
    # ---- R1: F bulk solution on a period block; R7c periods of F
    def bulk_ok(P, A, D):
        u = np.arange(0, A)[:, None] + 10 * A + m; d = np.arange(0, D)[None, :] + 10 * D + m
        bad = np.zeros((A, D), bool)
        for s in S: bad |= P(u - s, d + s) | P(u - s, d - s)
        return bool((P(u, d) == (((d - u) % 2 == 0) & (d % n != 0) & ~bad)).all())
    def per_ok(P, A, D, v):
        u = np.arange(0, A)[:, None] + 10 * A + abs(v[0]) + abs(v[1]); d = np.arange(0, D)[None, :] + 10 * D + abs(v[0]) + abs(v[1])
        return bool((P(u + v[0], d + v[1]) == P(u, d)).all())
    AF = 2 * q; DF = p * 2 * q // math.gcd(p, 2 * q)
    Fg = lambda u, d: Ff(u + 0 * d, d + 0 * u)
    rep("R1 F bulk solution on a period block %dx%d; periods (2q,0),(p,p)" % (AF, DF), bulk_ok(Fg, AF, DF) and per_ok(Fg, AF, DF, (2 * q, 0)) and per_ok(Fg, AF, DF, (p, p)))
    rep("R7c t_{e,i} = (T_i + K_{o,i} tau_{o,i}, B) for every i, (Theta,0) and (tau_{E,i},0) in Per(F)",
        all(per_ok(Fg, AF, DF, te[i]) and per_ok(Fg, AF, DF, (tauE[i], 0)) for i in range(k)) and per_ok(Fg, AF, DF, (Th, 0)), "t_e %s" % te)
    edge = G["edge"]; emax = int(edge[Uk:Ue + 1].max())
    rep("Z = F for all d > %d on every window row (edge), so tiles/strips are F out to the held end" % emax, emax < W - 6 * m - B)
    # ---- R8_k non-degeneracy
    ua8 = c_(eps[0] - he); ub8 = c_(eps[k] - he)          # integer u with eps_0 - h_e <= u < eps_k - h_e
    emax0 = int(edge[ua8:ub8].max()); thr = E[k] - om + m
    rep("R8_k non-degeneracy: max e(u) over eps_0-h_e <= u < eps_k-h_e is %d >= E_k - omega + m = %.2f" % (emax0, float(thr)), emax0 >= thr, "margin %.2f" % (emax0 - float(thr)))
    info.update(emax0=emax0, thr=float(thr), B=B, Th=Th)
    # ---- R2 phases, R7d, R9 (per tent)
    def fit(u0, d0):
        blk = Zr(u0, u0 + PA - 1)[:, d0:d0 + PD].copy()
        return lambda u, d: blk[(u - u0) % PA, (d - d0) % PD]
    for i in range(k):
        for side in "LR":
            if side == "L": pc = QL(i); u0 = int(eps[i]) - PA // 2; d0 = int(E[i] / 2) - PD // 2
            else: pc = QR(i); u0 = beta[i + 1] - PA // 2; d0 = int(E[i + 1] / 2) - PD // 2
            ua, ub, f, _ = pc; U = grid(ua, ub); mk = f(U)
            inside = ua <= u0 and u0 + PA - 1 <= ub and mk[u0 - ua:u0 - ua + PA, d0:d0 + PD].all()
            rep("R2 sample block %dx%d of P_%s,%d at (%d,%d) lies inside Q%s_%d" % (PA, PD, side, i, u0, d0, side, i), inside)
            if not inside: continue
            P = fit(u0, d0)
            rep("R2 P_%s,%d (periods (%d,0),(0,%d)) is a bulk solution on a period block" % (side, i, PA, PD), bulk_ok(P, PA, PD))
            bad = int((mk & (Zr(ua, ub) != P(U, DD))).sum())
            rep("R2 Z = P_%s,%d on Q%s_%d" % (side, i, side, i), bad == 0, "%d of %d cells differ" % (bad, int(mk.sum())))
            if side == "L":
                vs = [so[i], (si[i][0], -si[i][1]), (th[i], 0)]; nm = "s_{o,%d}, s_{i,%d}, (theta_%d,0)" % (i, i, i); rest = (tauB[i], 0); rn = "tau_{B,%d}" % i
            else:
                j = (i + 1) % k
                vs = [(si[i][0], -si[i][1]), so[j], (the[i], 0)]; nm = "s_{i,%d}, s_{o,%d}, (theta^e_%d,0)" % (i, j, i); rest = (tauE[i], 0); rn = "tau_{E,%d}" % i
            rep("R7d %s in Per(P_%s,%d)" % (nm, side, i), all(per_ok(P, PA, PD, v) for v in vs))
            rep("R9 (%s,0) = (%d,0) in Per(P_%s,%d)" % (rn, rest[0], side, i), per_ok(P, PA, PD, rest))
    # ---- R3 flights and rest strips
    for r in range(k + 1):
        i = r % k
        tests = [("O_%d under s_{o,%d} = %s" % (r, i, so[i]), Os(r), so[i])]
        if r < k: tests += [("I_%d under s_{i,%d} = %s" % (r, i, (si[i][0], -si[i][1])), Is(r), (si[i][0], -si[i][1])),
                            ("SB_%d under (tau_B,0) = (%d,0)" % (r, tauB[i]), SB(r), (tauB[i], 0)), ("SE_%d under (tau_E,0) = (%d,0)" % (r, tauE[i]), SE(r), (tauE[i], 0))]
        for nm, pc, v in tests:
            bad, t = inv(pc, v); rep("R3 Z invariant on " + nm, bad == 0 and t > 0, "%d of %d cell pairs differ" % (bad, t))
    # ---- R4 alignment: trip-k pieces are translates of trip-0 pieces, in Z
    tb = (T0, 0)
    for nm, pc, v in (("tile B_b,0 + t_b, t_b = %s" % (tb,), Bb(0), tb), ("tile B_e,0 + t_e, t_e = %s" % (te[0],), Be(0, W - B), te[0]), ("strip O_0 + t_b (inside O_%d)" % k, Os(0), tb)):
        bad, t = transl(pc, v); rep("R4 Z = translate of Z on " + nm, bad == 0 and t > 0, "%d of %d cells differ" % (bad, t))
    ua, ub, f, _ = Os(0); U = grid(ua, ub); mk0 = f(U); ka, kb, fk, _ = Os(k)
    rep("R4 O_0 + t_b lies inside O_%d" % k, ka <= ua + T0 and ub + T0 <= kb and bool((~mk0 | fk(U + T0)).all()))
    ok = not fails
    out("RESULT wall S %s n %d: %s | k = %d, B_k = %d, Theta_k = %d, 4B^2/Theta = %s = %.4f (M(a)^2 ~ this times a), T_0 = %d | R5 %s" % (
        S, n, "ALL CONDITIONS HOLD" if ok else "SOME CONDITION FAILS", k, B, Th, Fr(4 * B * B, Th), 4 * B * B / Th, T0, r5))
    # ---- prediction tests (not part of the certificate): later tiles, where the window reaches them
    if pred:
        npred = 0
        def tryp(nm, pc, v):
            nonlocal npred
            ua, ub, f, _ = pc
            if ub + v[0] <= Ue and ua >= Uk:
                bad, t = transl(pc, v); npred += 1; out("prediction (Theorem G-R_k part 1): Z = translate on %s : %d of %d cells differ" % (nm, bad, t))
        for i in range(1, k):
            tryp("B_b,%d + (T_%d,0) = trip %d" % (i, i, k + i), Bb(i), (T[i], 0)); tryp("B_e,%d + t_e,%d = trip %d" % (i, i, k + i), Be(i, W - B), te[i])
        tryp("B_b,0 + (2T_0+Theta,0) = trip %d" % (2 * k), Bb(0), (2 * T0 + Th, 0)); tryp("B_e,0 + 2t_e,0+(Theta,0) = trip %d" % (2 * k), Be(0, W - 2 * B), (2 * te[0][0] + Th, 2 * B))
        if npred == 0: out("prediction: window too short for any tile beyond trip %d (lean window)" % k)
    return ok, fails, info


if __name__ == "__main__":
    key = sys.argv[1]; fullw = len(sys.argv) > 2 and sys.argv[2] == "full"
    C = json.load(open("%s/params/%s.json" % (HERE, key)))
    if not fullw: C = lean(C)
    print("mode", "full" if fullw else "lean"); print("params", json.dumps(C))
    ok, fails, info = check(C)
    print("FINAL wall %s: %s" % (key, "CERTIFIED (R1-R9 of Theorem G-R_k)" if ok else "NOT CERTIFIED: " + "; ".join(f[:60] for f in fails)))
