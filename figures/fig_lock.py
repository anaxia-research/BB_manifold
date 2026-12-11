"""Figure 3: the lock at E0^6. The eight line bundles L^0,...,L^15 of the stacked squares at the corners
(e1, e2, height = shift e1 + e2 + 2 e3); the twelve steps coloured by the sign epsilon (blue +1, red -1); the eight
diamonds as translucent quadrilaterals; at each corner its potential phi from the u^2 gluing."""
import numpy as np, matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from mpl_toolkits.mplot3d.art3d import Poly3DCollection
bit = lambda i, k: (i >> k) & 1
ex = [0, 1, 2, 4, 10, 12, 13, 15]
pot = [r'$1$', r'$\vartheta$', r'$g$', r'$\vartheta^2 g$', r'$\vartheta gh$', r'$\vartheta^3 gh$', r'$\vartheta^4 gh$',
       r'$\vartheta^4 ghS$']
P = {i: np.array([1.6 * (bit(i, 0) - bit(i, 1)) + 1.1 * bit(i, 2), 1.2 * (bit(i, 0) + bit(i, 1) - 1) + 1.6 * bit(i, 2), bit(i, 0) + bit(i, 1) + 2 * bit(i, 2)],
                 float) for i in range(8)}
sq = lambda i: bit(i, 0) + bit(i, 1) + 2 * bit(i, 2)
steps = [(a, b) for a in range(8) for b in range(8) if sq(b) == sq(a) + 1]
neg = {(2, 4), (2, 10), (10, 12), (10, 13), (13, 15)}
mids = lambda a, c: [b for b in range(8) if (a, b) in steps and (b, c) in steps]
dia = [(a, c) for a in range(8) for c in range(8) if sq(c) == sq(a) + 2]
fig = plt.figure(figsize=(11, 10), dpi=220)
ax = fig.add_subplot(111, projection='3d', computed_zorder=False)
cm = plt.get_cmap('turbo')
for j, (a, c) in enumerate(dia):
    b, b2 = mids(a, c)
    quad = [P[a], P[b], P[c], P[b2]]
    ax.add_collection3d(Poly3DCollection([quad], facecolors=[cm(0.08 + 0.84 * j / 7)], alpha=0.16, edgecolors='none', zorder=1))
# floors
for f, col in ((0, '#3a86ff'), (1, '#ff006e')):
    idx = [i for i in range(8) if bit(i, 2) == f]
    ctr = np.mean([P[i] for i in idx], axis=0)
for (a, b) in steps:
    s = -1 if (ex[a], ex[b]) in neg else 1
    col = '#d62828' if s < 0 else '#1d4ed8'
    diag = bit(a, 2) != bit(b, 2)
    for lw, al in ((9, 0.08), (5, 0.18), (2.4, 1.0)):
        ax.plot(*zip(P[a], P[b]), color=col, lw=lw if not diag else lw * 0.85, alpha=al, ls='-' if not diag else (0, (5, 2)), zorder=3)
    m = 0.55 * P[a] + 0.45 * P[b]; d = P[b] - P[a]
    ax.quiver(*m, *(0.12 * d), color=col, arrow_length_ratio=1.0, lw=1.6, zorder=4)
for i in range(8):
    c = cm(ex[i] / 15)
    ax.scatter(*P[i], s=520, color=c, edgecolors='white', linewidths=2, depthshade=False, zorder=6)
    ax.text(P[i][0], P[i][1], P[i][2] + 0.02, fr'$L^{{{ex[i]}}}$', ha='center', va='center', fontsize=9.5, color='white',
            weight='bold', zorder=7)
    ax.text(P[i][0] + 0.32, P[i][1] - 0.1, P[i][2] + 0.18, pot[i], fontsize=12, color='#222222', zorder=7)
ax.text2D(0.03, 0.12, 'steps with $\\varepsilon=+1$', color='#1d4ed8', transform=ax.transAxes, fontsize=12)
ax.text2D(0.03, 0.085, 'steps with $\\varepsilon=-1$:  $2\\to4,\\ 2\\to10,\\ 10\\to12,\\ 10\\to13,\\ 13\\to15$', color='#d62828',
          transform=ax.transAxes, fontsize=12)
ax.text2D(0.03, 0.05, 'dashed: the four diagonals $1\\to10,\\ 2\\to10,\\ 4\\to12,\\ 4\\to13$ joining the floors; '
          'shaded: the eight diamonds', color='#333333', transform=ax.transAxes, fontsize=11)
ax.set_xlim(-3.0, 3.6); ax.set_ylim(-1.6, 2.8); ax.set_zlim(-0.3, 4.4); ax.set_box_aspect((6.6, 4.4, 4.7), zoom=1.1)
ax.view_init(elev=16, azim=-159); ax.set_axis_off()
fig.text(0.5, 0.95, 'The lock at $E_0^6$: Bhattacharjee\'s stacked squares', ha='center', fontsize=17, color='#14213d')
fig.text(0.5, 0.92, r'twelve steps, eight anticommuting diamonds, the potentials of the $u^2$ gluings; target $\dim\mathrm{Ext}^2=57$; height $=$ shift',
         ha='center', fontsize=11.5, color='#444444')
plt.subplots_adjust(0, 0, 1, 1); fig.savefig('fig_bb_lock.png', dpi=220); print('ok')
