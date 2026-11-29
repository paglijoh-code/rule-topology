import sys; sys.path.insert(0, "m11/t44_F1table"); from lab44 import *
n = int(sys.argv[1]); k = int(sys.argv[2]); step = int(sys.argv[3]); N, h, p, c = par(n)
A = rk(n, k+1) + 1; D = p*(k+6); R = table(n, A, D); lab, gap, B = labels2(R, n)
kL = (N*(k-2) - 4) % h; kR = (N*(k-3) + n - 3) % h
nb = lab.shape[1]; J = np.arange(nb)
for a in range(rk(n, k), A, step):
    fl = Fform.F_label(np.array(a), J, n); pl = Fform.PL_label(J - a - kL, n); pr = Fform.PR_label(J - a - kR, n)
    s = []
    for j in range(nb):
        m, g = lab[a, j], gap[a, j]
        if g == 7: s.append("7")
        elif g == 0: s.append("X")
        elif m == fl[j]: s.append("f" if m != pl[j] and m != pr[j] else "F")
        elif m == pl[j] and m == pr[j]: s.append("b")
        elif m == pl[j]: s.append("l")
        elif m == pr[j]: s.append("r")
        else: s.append("?")
    print("%5d %s" % (a, "".join(s)))
