<p align="center">
  <img src="figures/fig_bb_threads.png" width="560" alt="The three threads of SL2^3: Hopf bands in S^3">
</p>

<h1 align="center">The Bhattacharjee–Bhattacharya manifold</h1>

<p align="center">
  <img src="https://img.shields.io/badge/Lean_4-36_theorems-7c5cff" alt="Lean 4: 36 theorems">
  <img src="https://img.shields.io/badge/axioms-standard_only-22d3ee" alt="Standard axioms only">
  <img src="https://img.shields.io/badge/Ω-119-ff006e" alt="Omega = 119">
</p>

A **Bhattacharjee–Bhattacharya manifold** (BB-manifold) is the six-dimensional shape that would make the exceptional Hodge classes of one family of abelian varieties algebraic. This repository holds its definition, its proved properties, the computation of its number **Ω = 119**, the Lean 4 checks of the finite facts, and the figures.

**Status.** No BB-manifold is known. Everything listed as proved below is proved. Whether a BB-manifold exists is open. If one exists, the exceptional classes on the squares of one Mumford family become algebraic.

## Definition

Let C be the Mumford curve and A = A<sub>t</sub> a Mumford fourfold over a point t of C. Its Hodge group is a form of SL<sub>2</sub><sup>3</sup>, and H<sup>1</sup>(A) = V<sub>1</sub> ⊗ V<sub>2</sub> ⊗ V<sub>3</sub>. On the Mumford square A × A the Hodge classes of degree four that are not combinations of products of divisor classes are called *exceptional*; there are two independent ones, δ<sub>1</sub> and δ<sub>2</sub>.

A BB-manifold for an exceptional class δ at t is a smooth projective variety Z of dimension six with a morphism f : Z → A × A, generically finite onto its image, such that f<sub>*</sub>[Z] ≡ Nδ modulo products of divisor classes, for some N ≠ 0.

## Dimensions

| | complex | real |
|---|---|---|
| A (Mumford fourfold) | 4 | 8 |
| A × A (Mumford square) | 8 | 16 |
| Z (BB-manifold) | 6 | 12 |
| codimension of Z, degree of its class | 2 | H<sup>4</sup> |

Z is Kähler, so its metric is positive definite: all twelve real directions are spatial, signature (12, 0). The real dimension 12 is the same number as F-theory's formal twelve dimensions, but F-theory works with signature (10, 2) and an elliptically fibred Calabi–Yau, and a BB-manifold is neither; the agreement is only a count.

## Properties

The proofs are in the papers below. See [`PROPERTIES.md`](PROPERTIES.md) for the full statements.

| Construction or result | Statement | Lean | Where |
|---|---|---|---|
| Deep Bhattacharjee, Ushashi Bhattacharya: the BB-manifold | q(Z) ≥ 8, K<sub>Z</sub> has sections, Ω<sup>1</sup><sub>Z</sub> and K<sub>Z</sub> are globally generated when f is an embedding (quasi-Calabi–Yau in this sense) | `Dimensions.dims`, `Dimensions.h10` | Hodge paper, Proposition v9:prop-qcy(i) |
| Deep Bhattacharjee, Ushashi Bhattacharya: general type | Z is of general type and its image is not fibred by translates of an abelian subvariety | new mathematics, proved in the paper; not formalized in Lean | Hodge paper, Proposition v9:prop-qcy(ii) |
| Deep Bhattacharjee, Ushashi Bhattacharya: no Calabi–Yau carrier | every subvariety of A × A whose class is Nδ modulo products of divisor classes is of general type; no Calabi–Yau variety, and no variety of Kodaira dimension below six, can carry δ by a generically finite map | new mathematics, proved in the paper; not formalized in Lean | Hodge paper, Corollary after Proposition v9:prop-qcy |
| Deep Bhattacharjee, Ushashi Bhattacharya: generic vanishing | H<sup>i</sup>(Z, f<sup>*</sup>P<sub>ξ</sub>) = 0 for i ≠ 6 and generic ξ, and χ(O<sub>Z</sub>) ≥ 0 | new mathematics, proved in the paper; not formalized in Lean | Hodge paper, Proposition v9:prop-qcy(iii) |
| Deep Bhattacharjee, Ushashi Bhattacharya: self-intersection | [Z]·[Z] = f<sub>*</sub>(K<sub>Z</sub><sup>2</sup> − c<sub>2</sub>(Z)) when f is an embedding | new mathematics, proved in the paper; not formalized in Lean | Hodge paper, Proposition v9:prop-qcy(v) |
| Deep Bhattacharjee, Ushashi Bhattacharya: closure from one BB-manifold | if a BB-manifold exists at one point with injective semiregularity map, δ is algebraic on every Mumford square of the family | new mathematics, proved in the paper; not formalized in Lean | Hodge paper, Theorem v9:thm-bbclosure |
| Deep Bhattacharjee, Ushashi Bhattacharya: Hodge classes of a Mumford square | 3 divisor classes, 8 Hodge classes in H<sup>4</sup>, 6 products, 2 exceptional classes | `MumfordSquare.sizes`, `MumfordSquare.hodge_counts`, `MumfordSquare.exceptional`; [`python/invariants.py`](python/invariants.py) | BB paper |
| Deep Bhattacharjee, Ushashi Bhattacharya: the number Ω | rank of HT<sup>2</sup> → H<sup>*</sup>, ξ ↦ ξ ⌟ ch(O<sub>Z</sub>): **119 of 120** for ch(O<sub>Z</sub>) = Nδ + γ, 110 for Nδ alone; 120 − 119 = 1 is the dimension of the Mumford curve | `Lock.omega_number`; [`python/omega.py`](python/omega.py) | BB paper |
| Deep Bhattacharjee: the lock at E<sub>0</sub><sup>6</sup> | the same rank is 57 of 66 at E<sub>0</sub><sup>6</sup>, 66 − 57 = 9 the dimension of the Weil family | `Lock.omega_number`; [`python/check57.py`](python/check57.py) | Hodge paper, Theorem thm:mirror |
| Deep Bhattacharjee: the stacked squares | twelve steps, four diagonals, eight diamonds, the sign choice that makes every diamond anticommute, the thirty-two threefolds | `StackedSquares.cube_shifts`, `StackedSquares.stacked_shifts`, `StackedSquares.twelve_steps`, `StackedSquares.four_diagonals`, `StackedSquares.eight_diamonds`, `StackedSquares.signs_anticommute`, `StackedSquares.threefolds_have_pm_one` | Hodge paper, Propositions v10:prop-cube to v10:prop-u2 |
| Deep Bhattacharjee: the key at a point of complex multiplication | abelian subvarieties open their own locks, with C(g,2) teeth (28 on a Mumford square), but never the lock of the family; a piece pulled back from an abelian fourfold has deposit e<sub>2</sub> + 4e<sub>1</sub> + 6e<sub>0</sub> ≥ 6; a key at a special point needs at least four quadrant pieces; at a special point 132 = 4 + 96 + 32 invariant monomials of degree four and 16 of degree two | `CMKey.vandermonde`, `CMKey.subtorus_teeth`, `CMKey.piece_teeth`, `CMKey.piece_deposit`, `CMKey.special_counts`, `CMKey.at_least_four`; the Ext formulas of the pieces are new mathematics, proved in the paper; not formalized in Lean | BB paper, Proposition 7.1, Lemmas 7.2, 7.3, Theorem 7.4, Proposition 2.7(iii) |
| Deep Bhattacharjee: Bhattacharjee's K3 surfaces | over every Mumford curve a projective K3 surface S<sub>t</sub> with ρ = 13 at non-special points, transcendental lattice the Lie algebra of the Hodge group, even Clifford algebra B and Kuga–Satake variety A<sub>t</sub><sup>32</sup>; for the genus-four Shimura families (n = 7, 9) the lattice L has signature (2, 7), determinants −2<sup>3</sup>·7<sup>6</sup> and −2<sup>3</sup>·3<sup>12</sup>, and discriminant groups (Z/2)<sup>3</sup> ⊕ (Z/7)<sup>6</sup> and (Z/2)<sup>3</sup> ⊕ (Z/3)<sup>6</sup> ⊕ (Z/9)<sup>3</sup> | `K3Route.signature_and_hodge`, `K3Route.picard`, `K3Route.lattice7`, `K3Route.lattice9`, `K3Route.nikulin`, `K3Route.units`, `K3Route.index`, `K3Route.ks_copies`; the existence of the surfaces (Nikulin's criterion, the period map) is new mathematics, proved in the paper; not formalized in Lean | BB paper, Lemma 9.1, Theorem 9.2, Example 9.3 |
| Deep Bhattacharjee: Bhattacharjee's transfer and Bhattacharjee's Lie class | if the Kuga–Satake Hodge conjecture holds for S<sub>t</sub>, the real multiplication on S<sub>t</sub> × S<sub>t</sub>, the algebraicity of the exceptional classes and the Hodge conjecture for A × A are equivalent; the Lie class λ on A<sup>4</sup> lies outside the span (dimension 7, computed) of the classes of E and the products of divisor classes in the 8-dimensional space of flat classes of type (1,1,1,1) | `K3Route.contraction`, `K3Route.lie_class_count` (the rank 7 is a numerical computation); the transfer is new mathematics, proved in the paper; not formalized in Lean | BB paper, Theorem 9.4 |
| Deep Bhattacharjee: the master equation of the lock | G(x) = x<sup>6</sup>G(x<sup>−1</sup>)<sup>T</sup> and χ(γ, γ) = 2048 + 0 − 2162 = −114 at E<sub>0</sub><sup>6</sup>; −114Δ<sup>2</sup> for Δγ; 128 280 with the last twist moved to 16; for a BB-manifold χ(O<sub>Z</sub>, O<sub>Z</sub>) = 2 − 2e<sub>1</sub> + 238 − 2e<sub>3</sub> + e<sub>4</sub> | `MasterEquation.blocks`, `MasterEquation.scaled`, `MasterEquation.twist_change`, `MasterEquation.p_data`, `MasterEquation.bb_master` | BB paper, Proposition 6.1, Remark 5.9 |
| Deep Bhattacharjee: Bhattacharjee's cancellation polynomial | P(x) − R(x) = (1 + x)D(x) with D ≥ 0 and d<sub>k</sub> = d<sub>5−k</sub> for every 0 ≤ e<sub>1</sub> ≤ 115, removing 47 777 626 pairs in all; so counting does not exclude a key | `MasterEquation.cancellation` | BB paper, Remark 6.2 |
| Deep Bhattacharjee, Ushashi Bhattacharya: the lock at E<sub>0</sub><sup>8</sup> | dim HT<sup>2</sup> = 28 + 64 + 28 = 120, and the Hodge-locus bound gives Ω ≤ 120 − 16 = 104 for the split Weil eightfolds over Q(i) (57 = 66 − 9 at E<sub>0</sub><sup>6</sup>, 119 = 120 − 1 on a Mumford square); the computed value Ω = 104 is floating point and not formalized in Lean | `MasterEquation.lock_counts`; [`python/check57.py`](python/check57.py) for E<sub>0</sub><sup>6</sup> | BB paper, Remark 4.12 |

## What a BB-manifold would and would not settle

- **Would settle:** the exceptional Hodge classes on the squares of one Mumford family (Theorem v9:thm-bbclosure).
- **Does not settle:** the Hodge conjecture for all abelian varieties, statement (F2) in general, the Riemann hypotheses beyond CM fields, or the Yang–Mills mass gap.
- **Calabi–Yau:** a BB-manifold is of general type, and the corollary above shows that nothing of lower Kodaira dimension can do its job. A Calabi–Yau variety can enter a construction only as an intermediate tool; the cycle that carries δ is always of general type. So a BB-manifold says nothing about open Calabi–Yau problems (finiteness of families, SYZ, mirror symmetry), nor about M-theory or F-theory compactifications, which need Ricci-flat special holonomy.

## Figures

| | |
|---|---|
| <img src="figures/fig_bb_threads.png" width="400"> | <img src="figures/fig_bb_family.png" width="400"> |
| **The three threads.** Each factor of SL<sub>2</sub><sup>3</sup> has compact form SU(2) ≅ S<sup>3</sup>; Hopf bands for V<sub>1</sub>, V<sub>2</sub>, V<sub>3</sub>, stereographically projected. Any two link once. | **The family.** Mumford squares over the Mumford curve (schematic surface), with the sheet Z<sub>t</sub> drawn as a gold band. Z<sub>t</sub> is a sketch, since no BB-manifold is known. |
| <img src="figures/fig_bb_lock.png" width="400"> | <img src="figures/fig_bb_spectrum.png" width="400"> |
| **The lock at E<sub>0</sub><sup>6</sup>.** Bhattacharjee's stacked squares: steps coloured by sign, diamonds shaded, potentials of the u<sup>2</sup> gluings at the corners. | **Ω as a spectrum.** Singular values of HT<sup>2</sup> → H<sup>*</sup>: rank 57 of 66, 110 of 120 and 119 of 120, with a gap of more than twelve orders of magnitude. |

## Layout and how to run

```
lean/BBManifold.lean     Lean 4 checks (no Mathlib; decide and decide +kernel, a few omega)
Axioms.lean              audit: every theorem depends only on propext, Classical.choice, Quot.sound
python/ext.py            exterior algebra and the contraction HT^2 -> H^*
python/invariants.py     Hodge classes of a Mumford square (writes bb_basis.npy)
python/omega.py          the number Omega (three random trials)
python/check57.py        the value 57 at E0^6
python/spectra.py        singular values of the three cases (writes results/spectra.npz)
figures/*.py             the four figures (white background); trim.py and pad.py give the four panels one common shape
results/                 outputs of the programs
```

```
lake build && lake env lean Axioms.lean        # Lean 4.24.0, see lean-toolchain
pip install -r requirements.txt
cd python && python invariants.py && python omega.py && python check57.py && python spectra.py
cd ../figures && for f in fig_*.py; do python $f; done
```

`invariants.py` needs about 1 GB of memory and a few minutes.

## Papers

- D. Bhattacharjee, U. Bhattacharya, *Proof of the Hodge Conjecture for All Abelian Varieties from Bounded CM Cycles*, Preprints.org [202602.0462](https://www.preprints.org/manuscript/202602.0462). Lean checks of that paper: [anaxia-research/fermat-hodge-](https://github.com/anaxia-research/fermat-hodge-).
- D. Bhattacharjee, U. Bhattacharya, *The Bhattacharjee–Bhattacharya Manifold and the Number of Its Lock* (in preparation).

## Authors

Deep Bhattacharjee ([ORCID 0000-0003-0466-750X](https://orcid.org/0000-0003-0466-750X)) and Ushashi Bhattacharya ([ORCID 0009-0002-2254-3914](https://orcid.org/0009-0002-2254-3914)). MIT License.
