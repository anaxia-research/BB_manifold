"""Hodge classes of a Mumford square A x A, the input of omega.py.
Omega for a BB-manifold: the number r of Theorem m:thm-lampcriterion for O_Z, Z a BB-manifold in A x A (A a Mumford
fourfold at a general point of the Mumford curve).  H^1(A x A, C) = V1 (x) V2 (x) V3 (x) W, W = C^2 (two factors), Hodge
group SL2^3 (Mumford), Hodge cocharacter on V1 only: H^{1,0} = e+ (x) V2 (x) V3 (x) W.  Hodge classes = sl2^3-invariants.
Divisor classes: invariants of degree 2.  Exceptional classes: invariants of degree 4 outside the products of divisors.
r = rank of HT^2 -> H^*, xi -> xi _| ch(O_Z), with ch(O_Z) = N delta + gamma (gamma in the divisor subalgebra, or any
Hodge class in degrees >= 6)."""
import numpy as np, itertools
from ext import Ext
from math import comb
X = Ext(8)
# generator index: (s, a, b, w) -> s=0 (e+): dz index a*4+b*2+w ; s=1 (e-): 8 + same
def gidx(s, a, b, w): return 8 * s + 4 * a + 2 * b + w
E = np.array([[0, 1], [0, 0]], float); F = E.T.copy(); H = np.diag([1.0, -1.0]); I2 = np.eye(2)
def on_factor(Mx, f):        # 16x16 matrix of Mx acting on factor f in (V1, V2, V3), identity on others and on W
    mats = [I2, I2, I2]; mats[f] = Mx
    out = np.zeros((16, 16))
    for (s, a, b, w) in itertools.product(range(2), repeat=4):
        for (s2, a2, b2, w2) in itertools.product(range(2), repeat=4):
            if w != w2: continue
            out[gidx(s2, a2, b2, w2), gidx(s, a, b, w)] = mats[0][s2, s] * mats[1][a2, a] * mats[2][b2, b]
    return out
GENS = [on_factor(M, f) for f in range(3) for M in (E, F, H)]
def degree_basis(k): return [m for m in range(1 << 16) if bin(m).count('1') == k]
def derivation_matrix(Mx, k):
    basis = degree_basis(k); pos = {m: i for i, m in enumerate(basis)}
    D = np.zeros((len(basis), len(basis)))
    for j, m in enumerate(basis):
        v = np.zeros(X.D, complex); v[m] = 1.0
        out = np.zeros(X.D, complex)
        for g in range(16):
            if not (m >> g) & 1: continue
            t = X.iota(g, v)
            for h in range(16):
                if Mx[h, g] != 0: out += Mx[h, g] * X.wedge(h, t)
        for mm in np.nonzero(np.abs(out) > 1e-12)[0]: D[pos[mm], j] = out[mm].real
    return D, basis
def invariants(k):
    Ds = []; basis = None
    for Mx in GENS:
        D, basis = derivation_matrix(Mx, k); Ds.append(D)
    A = np.vstack(Ds); u, s, vh = np.linalg.svd(A, full_matrices=False)   # A is tall, so vh is square
    null = vh[np.sum(s > 1e-9):].T
    vecs = []
    for c in null.T:
        v = np.zeros(X.D, complex); v[basis] = c; vecs.append(v)
    return vecs
D2 = invariants(2); print('degree-2 invariants (divisor classes on A x A):', len(D2), flush=True)
D4 = invariants(4); print('degree-4 invariants (Hodge classes in H^4):', len(D4), flush=True)
P = np.array([X.mul(a, b) for a in D2 for b in D2]); Q = np.array(D4)
rk = np.linalg.matrix_rank(P, tol=1e-8); print('span of products of divisor classes in H^4:', rk, '; exceptional:', len(D4) - rk)
up, sp, vhp = np.linalg.svd(P, full_matrices=False); Pb = vhp[:rk]
Qc = Q - (Q @ Pb.conj().T) @ Pb; uq, sq, vhq = np.linalg.svd(Qc, full_matrices=False); EX = vhq[:np.sum(sq > 1e-8)]
print('exceptional directions:', EX.shape[0])
np.save('bb_basis.npy', {'D2': np.array(D2), 'D4': Q, 'EX': EX}, allow_pickle=True)
