"""Singular values of the contraction HT^2 -> H^*, xi -> xi _| ch, for the three cases of the lock:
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
delta = rc(EX.shape[0]) @ EX
vA = delta; vB = delta + sum(rand_div(k) for k in range(2, 9))
sA = np.linalg.svd(X.ht2_images(vA), compute_uv=False); sB = np.linalg.svd(X.ht2_images(vB), compute_uv=False)
n = 6; Y = Ext(n); rng2 = np.random.default_rng(7)
theta = sum(Y.mono([k, n + k], 0.5j) for k in range(n)); pw = [Y.mono([])]
for k in range(1, n + 1): pw.append(Y.mul(theta, pw[-1]))
alpha = Y.mono([0, 1, 2, n + 3, n + 4, n + 5]); abar = Y.mono([n + 0, n + 1, n + 2, 3, 4, 5])
c = rng2.normal(size=n + 1); c[0] = 0
v6 = 2.0 * (alpha + abar) + sum(c[k] * pw[k] for k in range(n + 1))
s6 = np.linalg.svd(Y.ht2_images(v6), compute_uv=False)
for name, s in [('E0^6', s6), ('N delta', sA), ('N delta + gamma', sB)]:
    r = int(np.sum(s > 1e-9 * s[0])); print(f'{name}: {r} of {len(s)}; sigma_r/sigma_1 = {s[r-1]/s[0]:.2e}, next = {s[r]/s[0] if r < len(s) else 0:.2e}')
np.savez('../results/spectra.npz', s6=s6, sA=sA, sB=sB)
