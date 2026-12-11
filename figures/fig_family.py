"""Figure 2: the family. Schematic: the base is a compact Riemann surface standing for the Mumford curve C (drawn with
genus two); over five points sit the fibres A_t x A_t (real dimension 16, drawn as 2-tori) and the sheets Z_t
(complex dimension 6, drawn as gold (1,2) bands). A BB-manifold at t deforms along C, the single direction left free
by the lock: 120 - 119 = 1."""
import numpy as np, matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib import cm
from matplotlib.colors import LinearSegmentedColormap, LightSource
from skimage import measure

n = 120
xs = np.linspace(-2.6, 2.6, n); ys = np.linspace(-1.6, 1.6, n); zs = np.linspace(-0.7, 0.7, 60)
X, Y, Z = np.meshgrid(xs, ys, zs, indexing='ij')
def torus(cx):
    return (np.sqrt((X - cx)**2 + Y**2) - 1.0)**2 + Z**2 - 0.42**2
F = torus(-1.05) * torus(1.05) - 0.012
verts, faces, normals, _ = measure.marching_cubes(F, 0, spacing=(xs[1] - xs[0], ys[1] - ys[0], zs[1] - zs[0]))
verts += np.array([xs[0], ys[0], zs[0]])

fig = plt.figure(figsize=(12, 9), dpi=220, facecolor='white')
ax = fig.add_subplot(111, projection='3d', computed_zorder=False)
cmap = LinearSegmentedColormap.from_list('base', ['#16324f', '#2a6f97', '#61a5c2', '#a9d6e5', '#f2e8cf'])
tri = verts[faces]
nz = normals[faces].mean(axis=1)
ls = LightSource(azdeg=315, altdeg=45)
light = np.clip(nz @ np.array([-0.4, -0.5, 0.77]), 0, 1)
hue = (tri[:, :, 0].mean(axis=1) + 2.6) / 5.2
cols = cmap(0.15 + 0.7 * hue); cols[:, :3] *= (0.55 + 0.45 * light)[:, None]
from mpl_toolkits.mplot3d.art3d import Poly3DCollection
pc = Poly3DCollection(tri, facecolors=cols, edgecolors='none', alpha=0.92, zorder=1)
ax.add_collection3d(pc)

# a loop on the base around the right handle: the free direction along C
s = np.linspace(0, 2 * np.pi, 300)
lx, ly, lz = 1.05 + 1.0 * np.cos(s), 1.0 * np.sin(s), 0.425 + 0 * s
ax.plot(lx, ly, lz + 0.01, color='#e09f3e', lw=2.6, zorder=5)
ax.quiver(lx[150], ly[150], lz[150] + 0.01, (lx[156] - lx[150]) * 6, (ly[156] - ly[150]) * 6, 0, color='#e09f3e',
          lw=2.5, arrow_length_ratio=0.6, zorder=6)

# fibres: small tori above five points, with the sheet Z_t as a gold (1,2) band
pts = [(-1.05 + np.cos(a), np.sin(a), 0.43) for a in (2.3, 3.4)] + [(1.05 + np.cos(a), np.sin(a), 0.43) for a in (0.2, 1.6, 4.4)]
u = np.linspace(0, 2 * np.pi, 60); v = np.linspace(0, 2 * np.pi, 30); U, V = np.meshgrid(u, v)
fibcols = ['#7b2cbf', '#3a86ff', '#ff006e', '#06d6a0', '#fb5607']
for j, (px, py, pz) in enumerate(pts):
    h = 1.55; Rr, rr = 0.36, 0.13
    ax.plot([px, px], [py, py], [pz, pz + h - 0.2], color='#555555', lw=0.8, ls=(0, (2, 2)), zorder=7)
    ax.scatter([px], [py], [pz], color='#e09f3e' if j == 3 else '#333333', s=30 if j == 3 else 14, zorder=8)
    TX = px + (Rr + rr * np.cos(V)) * np.cos(U); TY = py + (Rr + rr * np.cos(V)) * np.sin(U) * 0.55
    TZ = pz + h + rr * np.sin(V) + 0.18 * (Rr + rr * np.cos(V)) * np.sin(U)
    ax.plot_surface(TX, TY, TZ, color=fibcols[j], alpha=0.28, linewidth=0.15, edgecolor=fibcols[j], shade=False, zorder=9)
    w = np.linspace(0, 2 * np.pi, 300); d = np.linspace(-0.28, 0.28, 5)
    Wm, Dm = np.meshgrid(w, d); bu, bv = Wm, 2 * Wm + 0.6 * j + Dm
    rr2 = rr * 1.04
    bx = px + (Rr + rr2 * np.cos(bv)) * np.cos(bu); by = py + (Rr + rr2 * np.cos(bv)) * np.sin(bu) * 0.55
    bz = pz + h + rr2 * np.sin(bv) + 0.18 * (Rr + rr2 * np.cos(bv)) * np.sin(bu)
    ax.plot_surface(bx, by, bz, color='#f4a300', alpha=0.85, linewidth=0, shade=False, zorder=10)
    for e in (0, -1):
        ax.plot(bx[e], by[e], bz[e], color='#9a5b00', lw=0.6, zorder=10)
    lab = r'$A_t\times A_t\supset Z_t$' if j == 3 else r'$A_s\times A_s$'
    ax.text(px, py, pz + h + 0.42, lab, fontsize=12 if j == 3 else 9.5, ha='center',
            color='#7a4a00' if j == 3 else '#333333', zorder=11)

ax.text(-3.6, -1.2, -1.3, r'Mumford curve $C$ (schematic surface)', fontsize=12, color='#16324f')
ax.text(2.2, -2.3, 0.2, r'free direction along $C$: $120-119=1$', fontsize=11.5, color='#9a4d00', bbox=dict(boxstyle='round,pad=0.3', fc='white', ec='#e09f3e', alpha=0.9))
ax.set_xlim(-2.7, 2.7); ax.set_ylim(-2.0, 2.0); ax.set_zlim(-0.8, 2.6)
ax.set_box_aspect((5.4, 4.0, 3.4), zoom=1.15); ax.view_init(elev=24, azim=-62); ax.set_axis_off()
fig.text(0.5, 0.94, 'The family: Mumford squares over the Mumford curve, and the sheets $Z_t$', ha='center', fontsize=16,
         color='#16324f')
fig.text(0.5, 0.905, r'$\dim_{\mathbb{C}} A_t\times A_t=8$ (drawn as a 2-torus), $\dim_{\mathbb{C}} Z_t=6$ (gold band); '
         r'no BB-manifold is known, so $Z_t$ is a sketch', ha='center', fontsize=11, color='#444444')
plt.subplots_adjust(0, 0, 1, 1)
fig.savefig('fig_bb_family.png', dpi=220, bbox_inches='tight', pad_inches=0.15)
print('ok', len(faces))
