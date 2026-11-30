"""lper271.py NMAX : least period (in d) of every row of Y (conc.block, every t1 in [0, q-2]) for n = 9..NMAX; expected p."""
import sys, os, numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
from conc import block
for n in range(9, int(sys.argv[1]) + 1, 6):
    q = n + 4; p = n * (n + 1) // 2; divs = [P for P in range(1, p) if p % P == 0]; worst = p
    for t1 in range(q - 1):
        B = block(n, t1)
        for row in B:
            lp = next((P for P in divs if (np.roll(row, P) == row).all()), p); worst = min(worst, lp)
    print("n", n, "p", p, "min over rows and t1 of the least period:", worst, "(== p)" if worst == p else "(PROPER DIVISOR)", flush=True)
