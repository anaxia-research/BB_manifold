"""Figure 4: Omega as a spectrum. Singular values (log scale, normalised by the largest) of the contraction
HT^2 -> H^*, xi -> xi _| ch, sorted, for E0^6 (57 of 66), a Mumford square with N delta (110 of 120) and with
N delta + generic divisor part (119 of 120). The rank is the number of values above the gap."""
import numpy as np, matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from mpl_toolkits.mplot3d.art3d import Poly3DCollection
d = np.load('../results/spectra.npz')
cases = [(d['s6'], r'$E_0^6$: polarised Weil shape', 57, '#3a86ff'), (d['sA'], r'Mumford square: $N\delta$', 110, '#8338ec'),
         (d['sB'], r'Mumford square: $N\delta+\gamma$', 119, '#ff006e')]
fig = plt.figure(figsize=(12, 8.6), dpi=220)
ax = fig.add_subplot(111, projection='3d', computed_zorder=False)
floor = -17
for k, (s, lab, r, col) in enumerate(cases):
    y = np.log10(np.maximum(s / s[0], 1e-17)); x = np.arange(1, len(s) + 1)
    for i in range(len(s)):
        c = col if i < r else '#222222'
        verts = [[(x[i] - 0.42, k, floor), (x[i] + 0.42, k, floor), (x[i] + 0.42, k, y[i]), (x[i] - 0.42, k, y[i])]]
        ax.add_collection3d(Poly3DCollection(verts, facecolors=[c], alpha=0.85 if i < r else 0.95, edgecolors='none', zorder=2 + k))
    ax.plot(x, [k] * len(x), y, color=col, lw=1.2, zorder=5 + k)
    fig.text(0.03, 0.20 - 0.036 * (2 - k), lab + f':  rank {r} of {len(s)}', color=col, fontsize=13, weight='bold')
gx = np.array([0, 125])
for gy in (-9,):
    for k in range(3): ax.plot(gx, [k, k], [gy, gy], color='#999999', lw=0.8, ls='--', zorder=1)
ax.set_xlim(0, 125); ax.set_ylim(-0.6, 2.6); ax.set_zlim(floor, 0.5)
ax.set_yticks([]); ax.set_xlabel('index of singular value', labelpad=10); ax.set_zlabel(r'$\log_{10}\,\sigma_i/\sigma_1$', labelpad=8)
ax.set_box_aspect((3.2, 1.6, 1.4), zoom=0.95); ax.view_init(elev=20, azim=-64)
ax.xaxis.pane.set_facecolor('#f6f8fc'); ax.yaxis.pane.set_facecolor('#f6f8fc'); ax.zaxis.pane.set_facecolor('#eef2fa')
fig.text(0.5, 0.955, r'$\Omega$ as a spectrum: the contraction $HT^2\to H^*$, $\xi\mapsto\xi\lrcorner\,\mathrm{ch}$',
         ha='center', fontsize=16, color='#14213d')
fig.text(0.5, 0.925, r'coloured: the rank; black: values at machine zero ($<10^{-14}$); the gap exceeds twelve orders of magnitude',
         ha='center', fontsize=11, color='#444444')
plt.subplots_adjust(0, 0, 1, 1); fig.savefig('fig_bb_spectrum.png', dpi=220); print('ok')
