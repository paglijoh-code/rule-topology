"""T272: heap period h of G4 S1={2,3,4,n,n+2} vs q=n+4. nice .venv/bin/python -I m11/t272_affine/g4h272.py"""
def heap_period(S, L=20000):  # same as tab272.py
    w = []
    for x in range(L):
        w.append(0 if any(s <= x and w[x - s] for s in S) else 1)
    tail = w[L // 2:]
    for h in range(1, L // 4):
        if all(tail[i] == tail[i + h] for i in range(len(tail) - h)):
            return h
for n in (9, 15, 21, 27):
    h = heap_period([2, 3, 4, n, n + 2])
    print("n", n, "h", h, "q=n+4", n + 4, "h/n", h, "/", n, "lam/B=q/n")
