"""Bhattacharjee-Bhattacharya manifold, figure 1: the three threads.
Each factor SL2 of the Mumford Hodge group SL2^3 has compact form SU(2) = S^3. The Hopf map S^3 -> S^2 has
great circles as fibres; the fibres over an arc of S^2 form a twisted band. Shown, stereographically projected
from (0,0,0,1): the bands over three arcs centred at three points of the equator 120 degrees apart (one for each
factor V1, V2, V3; any two link once), the Clifford torus that carries their core circles, and the 2-sphere
x4 = 0.72 of S^3 as the outer grid."""
import numpy as np, matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap

def proj(z1, z2):
    x1, x2, x3, x4 = z1.real, z1.imag, z2.real, z2.imag
    d = 1 - x4
    return x1 / d, x2 / d, x3 / d

def fibre_pts(eta, phi, t):
    return np.cos(eta / 2) * np.exp(1j * t), np.sin(eta / 2) * np.exp(1j * (t + phi))

BG = '#040a18'
fig = plt.figure(figsize=(10, 10), dpi=220, facecolor=BG)
ax = fig.add_subplot(111, projection='3d', computed_zorder=False)
ax.set_facecolor(BG)

# outer sphere: the 2-sphere x4 = a of S^3 projects to the sphere of radius sqrt((1+a)/(1-a))
tb = np.linspace(0, 2 * np.pi, 400); rmax = 0
for k in range(3):
    for e in np.linspace(np.pi / 2 - 0.42, np.pi / 2 + 0.42, 9):
        x, y, zz = proj(*fibre_pts(e, 2 * np.pi * k / 3, tb)); rmax = max(rmax, np.max(np.sqrt(x**2 + y**2 + zz**2)))
R = 1.04 * rmax; a = (R**2 - 1) / (R**2 + 1); print('outer sphere radius', R, 'x4 =', a)
u = np.linspace(0, 2 * np.pi, 120); v = np.linspace(0, np.pi, 60)
U, V = np.meshgrid(u, v)
ax.plot_surface(R * np.cos(U) * np.sin(V), R * np.sin(U) * np.sin(V), R * np.cos(V), color='#1b3a66', alpha=0.10,
                linewidth=0, shade=False, zorder=0)
for lat in np.linspace(-80, 80, 17):
    th = np.radians(lat); ax.plot(R * np.cos(th) * np.cos(u), R * np.cos(th) * np.sin(u), R * np.sin(th) * np.ones_like(u),
                                  color='#6fa8ff', lw=0.35, alpha=0.35, zorder=1)
for lon in np.linspace(0, 180, 13)[:-1]:
    ph = np.radians(lon); w = np.linspace(0, 2 * np.pi, 200)
    ax.plot(R * np.cos(w) * np.cos(ph), R * np.cos(w) * np.sin(ph), R * np.sin(w), color='#6fa8ff', lw=0.35, alpha=0.35, zorder=1)
# coordinate cross through the centre
for d in np.eye(3):
    ax.plot(*[np.array([-1.15 * R, 1.15 * R]) * d[k] for k in range(3)], color='#9fc4ff', lw=0.5, alpha=0.4, zorder=1)

# Clifford torus eta = pi/2, faint mesh
s = np.linspace(0, 2 * np.pi, 90); tt = np.linspace(0, 2 * np.pi, 90)
S, T = np.meshgrid(s, tt)
X, Y, Z = proj(np.cos(np.pi / 4) * np.exp(1j * S), np.sin(np.pi / 4) * np.exp(1j * T))
ax.plot_wireframe(X, Y, Z, rstride=6, cstride=6, color='#88b4ff', lw=0.25, alpha=0.30, zorder=2)

# three Hopf bands
cmaps = [LinearSegmentedColormap.from_list('g', ['#7a4a00', '#ffcf5a', '#fff4c9']),
         LinearSegmentedColormap.from_list('b', ['#0a3a7a', '#4fb3ff', '#d6f0ff']),
         LinearSegmentedColormap.from_list('r', ['#6a0a3a', '#ff5fa2', '#ffd6e8'])]
edge = ['#ffd77a', '#7fd0ff', '#ff8fc0']
names = [r'$V_1$', r'$V_2$', r'$V_3$']
t = np.linspace(0, 2 * np.pi, 400)
for k in range(3):
    phi = 2 * np.pi * k / 3
    etas = np.linspace(np.pi / 2 - 0.42, np.pi / 2 + 0.42, 26)
    Tm, Em = np.meshgrid(t, etas)
    z1, z2 = fibre_pts(Em, phi, Tm)
    X, Y, Z = proj(z1, z2)
    shade = (np.cos(Tm + phi) + 1) / 2 * 0.75 + 0.2
    ax.plot_surface(X, Y, Z, facecolors=cmaps[k](shade), alpha=0.55, linewidth=0, shade=False, rstride=1, cstride=2,
                    zorder=3 + k)
    for e in (etas[0], etas[-1]):                  # glowing rims
        x, y, zz = proj(*fibre_pts(e, phi, t))
        for lw, al in ((5.0, 0.06), (2.6, 0.15), (1.2, 0.55), (0.5, 1.0)):
            ax.plot(x, y, zz, color=edge[k], lw=lw, alpha=al, zorder=6 + k)
    x, y, zz = proj(*fibre_pts(np.pi / 2, phi, t))  # core fibre
    ax.plot(x, y, zz, color='white', lw=0.7, alpha=0.9, zorder=9)
    xo, yo, zo = proj(*fibre_pts(etas[-1], phi, t)); i = np.argmax(xo**2 + yo**2 + zo**2)
    ax.text(xo[i] * 1.07, yo[i] * 1.07, zo[i] * 1.07 + 0.15, names[k], color=edge[k], fontsize=19, zorder=10)

# Hopf fibres over a ring of points: thin threads
for m in range(24):
    x, y, zz = proj(*fibre_pts(np.pi / 2 + 0.75 * np.sin(m), 2 * np.pi * m / 24, t))
    out = x**2 + y**2 + zz**2 > (0.985 * R)**2; x, y, zz = [np.where(out, np.nan, c) for c in (x, y, zz)]
    ax.plot(x, y, zz, color='#cfe3ff', lw=0.3, alpha=0.4, zorder=2)

lim = 1.02 * R
ax.set_xlim(-lim, lim); ax.set_ylim(-lim, lim); ax.set_zlim(-lim, lim); ax.set_box_aspect((1, 1, 1), zoom=1.32)
ax.view_init(elev=22, azim=38); ax.set_axis_off()
fig.text(0.5, 0.955, 'Bhattacharjee–Bhattacharya manifold: the three threads of $SL_2^3$', color='#eaf2ff',
         ha='center', fontsize=17)
fig.text(0.5, 0.925, r'Hopf bands in $SU(2)\cong S^3$ for $V_1, V_2, V_3$, stereographically projected; '
         r'$H^1(A)=V_1\otimes V_2\otimes V_3$', color='#a9c3ea', ha='center', fontsize=11.5)
fig.text(0.5, 0.035, r'$\dim_{\mathbb{C}} Z = 6$,   $\dim_{\mathbb{C}} A\times A = 8$,   '
         r'$\Omega = \operatorname{rank}(HT^2 \to H^*) = 119 = 120 - 1$', color='#ffe39a', ha='center', fontsize=13)
plt.subplots_adjust(0, 0, 1, 1)
fig.savefig('fig_bb_threads.png', facecolor=BG, dpi=220)
print('ok')
