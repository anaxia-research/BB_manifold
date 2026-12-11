"""The Bhattacharjee-Bhattacharya number Omega. For ch(O_Z) = N delta + gamma on a Mumford square, r = rank of
HT^2 -> H^*, xi -> xi _| ch (the number of the criterion). Three random trials. Run invariants.py first.
Singular values of the contraction HT^2 -> H^*, xi -> xi _| ch, for the three cases of the lock:
E0^6 with the polarised Weil shape (57 of 66), and a Mumford square with N delta (110 of 120) and
N delta + generic divisor part (119 of 120). Uses the invariants saved in bb_basis.npy. Saves spectra.npz."""
import numpy as np
from ext import Ext
B = np.load('bb_basis.npy', allow_pickle=True).item(); D2, EX = list(B['D2']), B['EX']
X = Ext(8)
def smul(b, a):
    out = np.zeros(X.D, complex)
    for m in np.nonzero(np.abs(b) > 1e-13)[0]:
        gens = [g for g in range(16) if (m >> g) & 1]; t = a.copy()
        for g in reversed(gens): t = X.wedge(g, t)
        out += b[m] * t
    return out
mono = {(0, 0, 0): X.mono([])}; layers = {0: [(0, 0, 0)]}
for k in range(1, 9):
    layers[k] = []
    for e in layers[k - 1]:
        for i in range(3):
            f = list(e); f[i] += 1; f = tuple(f)
            if f not in mono: mono[f] = smul(D2[i], mono[e]); layers[k].append(f)
rng = np.random.default_rng(5)
def rc(n): return rng.normal(size=n) + 1j * rng.normal(size=n)
def rand_div(k): fs = layers[k]; c = rc(len(fs)); return sum(ci * mono[f] for ci, f in zip(c, fs))
res = []
for trial in range(3):
    delta = rc(EX.shape[0]) @ EX
    vA = delta; vB = delta + sum(rand_div(k) for k in range(2, 9))
    dmul = [smul(mono[f], delta) for k in range(1, 7) for f in layers[k]]
    vC = vB + sum(c * d for c, d in zip(rc(len(dmul)), dmul))
    rA, n = X.rank(vA); rB, _ = X.rank(vB); rC, _ = X.rank(vC)
    print(f'trial {trial}: r(N delta) = {rA}, r(N delta + divisor part) = {rB}, r(+ delta x divisors) = {rC}  of {n}', flush=True)
for j in range(EX.shape[0]):
    print(f'exceptional basis direction {j}: r = {X.rank(EX[j])[0]}, with divisor part {X.rank(EX[j] + sum(rand_div(k) for k in range(2, 9)))[0]}')
