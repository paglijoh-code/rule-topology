import sys, pickle, struct, numpy as np
sys.argv = sys.argv[:1]
import csim
from cert import Strips, load, gs2
import os
T = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tables')
R0, R1 = load('C1big', [1,2,5,6], [2,3,6], 5, [0,1,2,3,4], 60000, 1800, 70, 5, T)
def recs(fn):
    with open(fn, 'rb') as f:
        while True:
            h = f.read(16)
            if len(h) < 16: return
            a, W = struct.unpack('qq', h); yield a, np.frombuffer(f.read(6 * W), dtype=np.uint8).reshape(6, W).astype(bool)
for a, tr in recs('truth0.bin'):
    print('sim vs rows.c table at', a, np.array_equal(tr[:, :1700], R0[a - 5:a + 1, :1700]))
T1 = Strips([2,3,6], R1, 5); a1, P = gs2(T1, 5)
xrows = [~R1[a] for a in range(a1, a1 + P)]
M = csim.Machine([1,2,5,6], 70, 2 * 35 + 48, xrows, a1, P, 5, 35)
s, ph, t, a, J = pickle.load(open(T + '/C1big.q35.a2500000.jumps.pkl', 'rb'))
want = {}
for n, j in enumerate(J): want.setdefault(j[0], []).append((n, j[4], j[5], j[6]))
want.setdefault(3841575, []).append(('X(2)', J[1343][4], J[1343][5], [4, 170, 111]))
ok = bad = 0; firstbad = None; seen = set()
for a, tr in recs('truth.bin'):
    for (n, sj, phj, tj) in want.get(a, []):
        ex = M.expand(sj, tj); w = min(ex.shape[1], tr.shape[1])
        good = np.array_equal(ex[:, :w], tr[:, :w]) and (phj == (a + 1 - a1) % P)
        seen.add(n)
        if good: ok += 1
        else:
            bad += 1
            if firstbad is None: firstbad = (n, a, tj, int(np.argmax((ex[:, :w] != tr[:, :w]).any(0))), w)
        if n in ('X(2)', 1343) or a in (610305, 1378695): print('row', a, 'jump', n, 't', tj, 'expand width', ex.shape[1], 'compared', w, 'MATCH' if good else 'MISMATCH')
print('jump states checked', ok + bad, 'match', ok, 'mismatch', bad, 'first bad', firstbad, 'unseen', len(J) + 1 - len(seen))
