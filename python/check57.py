"""Validation at A0 = E0^6: v = N*omega + sum_k c_k theta^k (polarised shape), omega in the Weil plane, theta = sum (i/2) dz dzbar.
The paper's target has r_0 = 57 (Theorem mirror, Corollary on the forty pieces)."""
import numpy as np
from ext import Ext
n = 6; X = Ext(n); rng = np.random.default_rng(1)
theta = sum(X.mono([k, n + k], 0.5j) for k in range(n))
pw = [X.mono([])]
for k in range(1, n + 1): pw.append(X.mul(theta, pw[-1]))
alpha = X.mono([0, 1, 2, n + 3, n + 4, n + 5]); abar = X.mono([n + 0, n + 1, n + 2, 3, 4, 5])
for label, om in [('alpha+abar', alpha + abar), ('generic in W', alpha + (0.3 + 0.7j) * abar), ('alpha only', alpha)]:
    for cs in ['none', 'generic c0=0', 'generic incl c0']:
        if cs == 'none': c = np.zeros(n + 1)
        else: c = rng.normal(size=n + 1); c[0] = 0 if cs == 'generic c0=0' else c[0]
        v = 2.0 * om + sum(c[k] * pw[k] for k in range(n + 1))
        r, d = X.rank(v); print(f"{label:14s} {cs:16s} r = {r} of {d}")
