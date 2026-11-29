"""Referee's own transcription of the closed form, written from the table in PROOF.md (not from law.py),
plus own small tables by direct game DP.  Nothing here imports the authors' code or reads e1.*."""
S0, S1, S2 = (1, 3, 4, 5, 6), (1, 4), (2, 4, 6)

def small_tables(A, B):
    """P-tables of the three modes on rows 0..A-1, cols 0..B-1 (A <= B), by game semantics.
    Needs the strip closed under moves: (a,b)->(a-s,b),(a,b-s) stay inside. Lower-left cells are inside too."""
    P = [[[False] * B for _ in range(A)] for _ in range(3)]
    for a in range(A):
        for b in range(B):
            for i in (2, 1, 0):
                win = i < 2 and P[i + 1][a][b]
                if not win:
                    for s in (S0, S1, S2)[i]:
                        if (a >= s and P[i][a - s][b]) or (b >= s and P[i][a][b - s]):
                            win = True; break
                P[i][a][b] = not win
    return P

_SM = small_tables(16, 2000)
TILE = [row[:8] for row in _SM[1][:8]]          # mode-1 tile from own DP
SMALL0 = _SM[0]                                 # mode-0 rows 0..15, cols 0..1999
PER0, FROM0 = 64, 200

def p1(a, b): return TILE[a % 8][b % 8]

def small_row(a, b):
    if b >= 1000: b = FROM0 + (b - FROM0) % PER0
    return SMALL0[a][b]

def Q(a, b):
    if b < a: a, b = b, a
    if a < 16: return small_row(a, b)
    k, r = a >> 3, a & 7
    L = 2 ** (k + 4); h = L >> 1
    m = b // L; t = b - m * L; e = b & 7
    if r in (0, 1, 4): return e == r
    if r == 5: return t == L - 2 or (e == 5 and t != L - 3)
    if r == 6: return t == L - 1 or (e == 6 and t != L - 2)
    if r == 7:
        if b == L - 2: return True
        if b < L - 2: return e == 7
        return e == 2 and b >= L + 10
    if r == 3: return t == h - 3 or (e == 3 and 3 <= t <= h - 5)
    # r == 2
    if t == L - 3: return True
    if m == 0:
        if e == 2: return b <= h + 2
        if e == 3: return h + 11 <= b <= L - 5
        return False
    if e == 7: return 7 <= t <= h - 9
    if e == 3: return h + 3 <= t <= L - 5
    return False

def R0(a, b):
    """value forced at (a,b) in mode 0 by the game rule, reading Q elsewhere"""
    if p1(a, b): return False
    for s in S0:
        if a >= s and Q(a - s, b): return False
        if b >= s and Q(a, b - s): return False
    return True
