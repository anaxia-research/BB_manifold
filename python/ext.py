"""Exterior algebra on 2n generators: dz_1..dz_n (bits 0..n-1) and dzbar_1..dzbar_n (bits n..2n-1).
HT^2 = H^0(wedge^2 T) + H^1(T) + H^2(O) acts on H^*(X) = wedge^*(U + Ubar) by
  d_a ^ d_b  -> iota_a iota_b,   dzbar_c (x) d_a -> dzbar_c ^ iota_a,   dzbar_c ^ dzbar_d -> wedge.
r(v) = rank of HT^2 -> H^*, xi -> xi _| v   (the criterion's number, Theorem m:thm-lampcriterion)."""
import numpy as np
def ops(N):
    M = np.arange(1 << N); pc = np.array([bin(m).count('1') for m in range(1 << N)])
    W, I = [], []
    for g in range(N):
        bit = 1 << g
        below = np.array([bin(m & (bit - 1)).count('1') for m in range(1 << N)])
        sgn = np.where(below % 2 == 0, 1.0, -1.0)
        W.append((bit, sgn)); I.append((bit, sgn))
    return W, I
class Ext:
    def __init__(self, n):
        self.n = n; self.N = 2 * n; self.D = 1 << self.N
        self.M = np.arange(self.D)
        self.sg = []
        for g in range(self.N):
            bit = 1 << g
            below = np.array([bin(int(m) & (bit - 1)).count('1') for m in self.M])
            self.sg.append(np.where(below % 2 == 0, 1.0, -1.0))
    def wedge(self, g, v):            # dz_g ^ v  (g = generator index)
        bit = 1 << g; out = np.zeros_like(v); mask = (self.M & bit) == 0
        out[self.M[mask] | bit] = self.sg[g][mask] * v[mask]; return out
    def iota(self, g, v):             # contraction with the dual vector of generator g
        bit = 1 << g; out = np.zeros_like(v); mask = (self.M & bit) != 0
        out[self.M[mask] ^ bit] = self.sg[g][mask] * v[mask]; return out
    def mono(self, gens, c=1.0):      # c * dz_{g1} ^ ... ^ dz_{gk}
        v = np.zeros(self.D, complex); v[0] = 1.0
        for g in reversed(gens): v = self.wedge(g, v)
        return c * v
    def mul(self, a, b):              # wedge product of two forms (dense)
        out = np.zeros(self.D, complex)
        for m in np.nonzero(np.abs(a) > 1e-14)[0]:
            gens = [g for g in range(self.N) if (m >> g) & 1]
            t = b.copy()
            for g in reversed(gens): t = self.wedge(g, t)
            out += a[m] * t
        return out
    def ht2_images(self, v):
        n = self.n; rows = []
        for a in range(n):
            for b in range(a + 1, n): rows.append(self.iota(a, self.iota(b, v)))
        for c in range(n):
            for a in range(n): rows.append(self.wedge(n + c, self.iota(a, v)))
        for c in range(n):
            for d in range(c + 1, n): rows.append(self.wedge(n + c, self.wedge(n + d, v)))
        return np.array(rows)
    def rank(self, v, tol=1e-9):
        R = self.ht2_images(v); s = np.linalg.svd(R, compute_uv=False)
        return int(np.sum(s > tol * s[0])), len(R)
