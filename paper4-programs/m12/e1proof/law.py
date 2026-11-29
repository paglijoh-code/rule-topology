"""Closed form Q for the E1 mode-0 table, upper triangle b >= a, rows a = 8k + r with k >= 2.
L = 2^(k+4), b = m L + t (0 <= t < L).  Rows a < 16 come from the brute-force table (periodic rows)."""
def q_formula(a, b):
    k, r = divmod(a, 8); L = 1 << (k + 4); h = L // 2; m, t = divmod(b, L); e = b % 8
    if r in (0, 1, 4): return e == r
    if r == 5: return (e == 5 and t != L - 3) or t == L - 2
    if r == 6: return (e == 6 and t != L - 2) or t == L - 1
    if r == 7: return (b < L - 2 and e == 7) or b == L - 2 or (b >= L + 10 and e == 2)
    if r == 2:
        if m == 0: return (e == 2 and b <= h + 2) or (e == 3 and h + 11 <= b <= L - 5) or b == L - 3
        return (e == 7 and 7 <= t <= h - 9) or (e == 3 and h + 3 <= t <= L - 5) or t == L - 3
    if r == 3: return (e == 3 and 3 <= t <= h - 5) or t == h - 3
