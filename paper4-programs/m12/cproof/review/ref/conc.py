import sys, pickle, numpy as np
Ns = [int(v) for v in sys.argv[1].split(',')]; sys.argv = sys.argv[:1]
import csim
from cert import Strips, load, gs2
import os
T = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tables')
R0, R1 = load('C1big', [1,2,5,6], [2,3,6], 5, [0,1,2,3,4], 60000, 1800, 70, 5, T)
T1 = Strips([2,3,6], R1, 5); a1, P = gs2(T1, 5)
M = csim.Machine([1,2,5,6], 70, 118, [~R1[a] for a in range(a1, a1 + P)], a1, P, 5, 35)
s, ph, t, a, J = pickle.load(open(T + '/C1big.q35.a2500000.jumps.pkl', 'rb'))
aj, p, kk, dl, sj, phj, tj = J[1343]; K0 = csim.key(sj, phj, tj)
for N in Ns:
    X = [4, 100 + 35 * N, 61 + 25 * N]; X1 = [4, 135 + 35 * N, 86 + 25 * N]; hits = [0]
    def stop(n, a, s_, p_, t_):
        if csim.key(s_, p_, t_) != K0: return False
        hits[0] += 1
        return list(t_) == X1 or hits[0] > 10
    try:
        s3, ph3, t3, a3, J3 = csim.run(M, sj, phj, X, 0, stop=stop)
        print('N', N, 'end', t3, 'want', X1, 'rows', a3, 'tau(N)', 1077090 + 308700 * N, 'OK' if (t3 == X1 and a3 == 1077090 + 308700 * N) else 'FAIL', 'jumps', len(J3), 'visits', hits[0], flush=True)
    except Exception as ex:
        print('N', N, 'EXC', type(ex).__name__, ex, flush=True)
