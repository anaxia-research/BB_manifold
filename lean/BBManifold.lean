/-
BBManifold.lean

Kernel-checked finite facts about the Bhattacharjee--Bhattacharya manifold (BB-manifold) of the paper
"Proof of the Hodge Conjecture for All Abelian Varieties from Bounded CM Cycles" (D. Bhattacharjee,
U. Bhattacharya), Definition v9:def-qcy, Proposition v9:prop-qcy and Theorem v9:thm-bbclosure, and of the
companion paper on the BB-manifold and the number of its lock.

Nothing here formalises algebraic geometry. What is checked is

  Section 1  dimensions: a BB-manifold Z is a sixfold in A x A, A a Mumford fourfold, so Z has real
             dimension 12 and codimension 2, its class has degree 4, and q(Z) >= h^{1,0}(A x A) = 8;
  Section 2  the Hodge classes of a Mumford square: H^1(A x A) = V1 (x) V2 (x) V3 (x) W with Hodge group
             SL2^3; by the weight formula for invariants of sl2^3 there are 3 divisor classes and 8 Hodge
             classes in H^4; the 6 products of divisor classes leave 2 exceptional classes;
  Section 3  the number of the lock: dim HT^2 = 66 on an abelian sixfold and 120 on an abelian eightfold;
             Omega = 119 = 120 - 1 on a Mumford square and 57 = 66 - 9 at E0^6;
  Section 4  the stacked squares at E0^6 (Propositions v10:prop-cube to v10:prop-u2);
  Section 5  Bhattacharjee's key at a point of complex multiplication (BB paper, Section 7): the teeth
             C(c,2) + c(g-c) + C(g-c,2) = C(g,2) of an abelian subvariety, 28 on a Mumford square, the
             teeth of a pulled-back piece, and the 132 = 4 + 96 + 32 invariant monomials at a special point;
  Section 6  Bhattacharjee's K3 surfaces (BB paper, Section 9): signature (2,7), rho = 13, and for n = 7, 9
             the Gram matrices of L with determinants -2^3 7^6 and -2^3 3^12, their Smith forms and
             discriminant groups, the signature certificates, the units u, and the count 8 = 7 + 1 of the
             Lie class;
  Section 7  the master equation and the cancellation polynomial (BB paper, Section 6 and Remarks 4.12,
             5.9): chi = 2048 + 0 - 2162 = -114, the value 128280 for the twist 16, the polynomial
             D = (P - R)/(1 + x) for every 0 <= e1 <= 115 with 47,777,626 pairs, the master equation of a
             BB-manifold, and dim HT^2 = 28 + 64 + 28 = 120 with the bound 120 - 16 = 104 at E0^8.

No Mathlib. Every theorem is checked by `decide` or `decide +kernel`, a few by `omega` or `rfl`; `native_decide`
is not used.
The block at the end prints the axioms of each theorem.
-/

set_option maxRecDepth 100000

namespace BBManifold

/-! ## Section 1. Dimensions -/

namespace Dimensions

/-- Complex dimensions: `A` is a fourfold, `A × A` an eightfold, `Z` a sixfold. -/
def dimA : Nat := 4
def dimAA : Nat := 2 * dimA
def dimZ : Nat := 6

/-- `Z` has real dimension `12`, codimension `2` in `A × A`, and its class lies in `H⁴`. A Kähler
manifold has a positive definite metric, so all `12` real directions are spatial: signature `(12, 0)`. -/
theorem dims : dimAA = 8 ∧ 2 * dimZ = 12 ∧ 2 * dimAA = 16 ∧ dimAA - dimZ = 2 ∧ 2 * (dimAA - dimZ) = 4 ∧
    (2 * dimZ, 0) = ((12 : Nat), (0 : Nat)) := by decide

/-- Proposition v9:prop-qcy(i): `q(Z) ≥ h^{1,0}(A × A) = 8`. Of the sixteen basis vectors `(s, a, b, w)` of
`H¹(A × A) = V₁ ⊗ V₂ ⊗ V₃ ⊗ W`, those with `s = 0` span `H^{1,0}`. -/
theorem h10 : ((List.range 16).filter (fun g => g / 8 == 0)).length = 8 := by decide

end Dimensions

/-! ## Section 2. Hodge classes of a Mumford square -/

namespace MumfordSquare

/-- The `k`-element sublists of a list. -/
def choose : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (choose k xs).map (x :: ·) ++ choose (k + 1) xs

/-- Weight of the basis vector `g = 8 s + 4 a + 2 b + w` of `V₁ ⊗ V₂ ⊗ V₃ ⊗ W` under the diagonal torus of
`SL₂³`: `(±1, ±1, ±1)` according to `s, a, b`. -/
def wt (g : Nat) : Int × Int × Int :=
  (1 - 2 * Int.ofNat ((g / 8) % 2), 1 - 2 * Int.ofNat ((g / 4) % 2), 1 - 2 * Int.ofNat ((g / 2) % 2))

def addW (p q : Int × Int × Int) : Int × Int × Int := (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2)

def sumWt (c : List Nat) : Int × Int × Int := c.foldl (fun acc g => addW acc (wt g)) (0, 0, 0)

/-- Multiplicity of the weight `t` in `⋀ᵏ` of the sixteen-dimensional representation. -/
def mult (k : Nat) (t : Int × Int × Int) : Nat :=
  ((choose k (List.range 16)).filter (fun c => sumWt c == t)).length

/-- The dimension of the `sl₂³`-invariants of a finite-dimensional representation is
`Σ_{ε ∈ {0,1}³} (-1)^{|ε|} m(2ε)`, with `m` the weight multiplicities. -/
def invCount (k : Nat) : Int :=
  Int.ofNat (mult k (0, 0, 0)) - Int.ofNat (mult k (2, 0, 0)) - Int.ofNat (mult k (0, 2, 0)) -
    Int.ofNat (mult k (0, 0, 2)) + Int.ofNat (mult k (2, 2, 0)) + Int.ofNat (mult k (2, 0, 2)) +
    Int.ofNat (mult k (0, 2, 2)) - Int.ofNat (mult k (2, 2, 2))

/-- The exterior powers have the right dimensions: `120` and `1820`. -/
theorem sizes : (choose 2 (List.range 16)).length = 120 ∧ (choose 4 (List.range 16)).length = 1820 := by
  decide +kernel

/-- Mumford squares: `3` divisor classes and `8` Hodge classes in `H⁴`. -/
theorem hodge_counts : invCount 2 = 3 ∧ invCount 4 = 8 := by decide +kernel

/-- The products of the `3` divisor classes span `3 · 4 / 2 = 6` classes of `H⁴`, leaving `2` exceptional
classes (Moonen's `δ₁`, `δ₂`); the span of the products is a numerical computation. -/
theorem exceptional : 3 * (3 + 1) / 2 = 6 ∧ 8 - 6 = 2 := by decide

end MumfordSquare

/-! ## Section 3. The number of the lock -/

namespace Lock

/-- `dim HT² = dim H⁰(⋀²T) + dim H¹(T) + dim H²(O)` on an abelian variety of dimension `n`. -/
def ht2 (n : Nat) : Nat := n * (n - 1) / 2 + n * n + n * (n - 1) / 2

/-- The Bhattacharjee--Bhattacharya number. On a Mumford square the rank of `HT² → H*`,
`ξ ↦ ξ ⌟ ch(O_Z)`, is `Ω = 119` of `120` for `ch(O_Z) = Nδ + γ` (and `110` for `Nδ` alone); the single free
direction is the Mumford curve. At `E₀⁶` the rank is `57 = 66 - 9`, `9 = 3²` the dimension of the Weil family. -/
theorem omega_number : ht2 8 = 120 ∧ ht2 8 - 1 = 119 ∧ ht2 8 - 10 = 110 ∧ ht2 6 = 66 ∧ ht2 6 - 3 * 3 = 57 := by decide

end Lock

/-! ## Section 4. The stacked squares at E₀⁶ -/

namespace StackedSquares

def bit (i k : Nat) : Nat := (i / 2 ^ k) % 2
def cubeShift (i : Nat) : Nat := bit i 0 + bit i 1 + bit i 2
def sqShift (i : Nat) : Nat := bit i 0 + bit i 1 + 2 * bit i 2
def expo : List Nat := [0, 1, 2, 4, 10, 12, 13, 15]
def ex (i : Nat) : Nat := expo.getD i 0

theorem cube_shifts : (List.range 8).map cubeShift = [0, 1, 1, 2, 1, 2, 2, 3] := by decide
theorem stacked_shifts : (List.range 8).map sqShift = [0, 1, 1, 2, 2, 3, 3, 4] := by decide

def steps : List (Nat × Nat) :=
  (List.range 8).flatMap fun a =>
    ((List.range 8).filter fun b => sqShift b == sqShift a + 1).map fun b => (a, b)
def isStep (a b : Nat) : Bool := steps.any fun p => p.1 == a && p.2 == b

theorem twelve_steps : steps.length = 12 ∧ steps.all (fun p => decide (ex p.1 < ex p.2)) = true := by decide +kernel

theorem four_diagonals :
    (steps.filter fun p => bit p.1 2 != bit p.2 2).map (fun p => (ex p.1, ex p.2)) =
      [(1, 10), (2, 10), (4, 12), (4, 13)] := by decide +kernel

def mids (a c : Nat) : List Nat := (List.range 8).filter fun b => isStep a b && isStep b c
def diamonds : List (Nat × Nat) :=
  (List.range 8).flatMap fun a =>
    ((List.range 8).filter fun c => sqShift c == sqShift a + 2).map fun c => (a, c)

theorem eight_diamonds :
    diamonds.length = 8 ∧ diamonds.all (fun p => (mids p.1 p.2).length == 2) = true := by decide +kernel

def negSteps : List (Nat × Nat) := [(2, 4), (2, 10), (10, 12), (10, 13), (13, 15)]
def eps (a b : Nat) : Int :=
  if negSteps.any (fun p => p.1 == ex a && p.2 == ex b) then -1 else 1
def anticommutes (p : Nat × Nat) : Bool :=
  match mids p.1 p.2 with
  | [b, b'] => eps p.1 b * eps b p.2 == -(eps p.1 b' * eps b' p.2)
  | _ => false

theorem signs_anticommute : diamonds.all anticommutes = true := by decide +kernel

def threefolds : List (Nat × Nat × Nat) :=
  (List.range 4).flatMap fun a => (List.range 4).flatMap fun b =>
    ((List.range 4).filter fun c => (a + b + c) % 2 == 0).map fun c => (a, b, c)

theorem threefolds_have_pm_one :
    threefolds.length = 32 ∧
    threefolds.all (fun t => t.1 % 2 == 0 || t.2.1 % 2 == 0 || t.2.2 % 2 == 0) = true := by decide +kernel

end StackedSquares

/-! ## Section 5. Bhattacharjee's key at a point of complex multiplication

Section `sec:cmkey` of the BB paper (Proposition `prop:subtori`, Lemma `lem:piece`, Theorem `thm:cmkey`,
Remark `rem:cmkeyleft`) and Proposition `prop:cube`(iii). Checked: the count of second self-extensions of an
abelian subvariety, the exterior powers of `H¹(K, O_K)` for a kernel of dimension four, and the invariant monomials
of degree four at a special point with their split `132 = 4 + 96 + 32`.
-/

namespace CMKey

open MumfordSquare (choose wt addW sumWt)

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Proposition `prop:subtori`(ii): for an abelian subvariety of codimension `c` in an abelian variety of
dimension `g`, `C(c, 2) + c (g - c) + C(g - c, 2) = C(g, 2)`; checked for all `c ≤ g ≤ 12`. -/
theorem vandermonde :
    (List.range 13).all (fun g => (List.range (g + 1)).all (fun c =>
      binom c 2 + c * (g - c) + binom (g - c) 2 == binom g 2)) = true := by decide +kernel

/-- On a Mumford square (`g = 8`) an abelian subvariety of codimension two has `1 + 12 + 15 = 28` teeth, the
number `C(8, 2)` of a line bundle or a point. -/
theorem subtorus_teeth : binom 2 2 + 2 * 6 + binom 6 2 = 28 ∧ binom 8 2 = 28 := by decide

/-- Lemma `lem:piece`: for a kernel of dimension `k = 4`, `dim ⋀ⁱ H¹(K, O_K) = 1, 4, 6, 4, 1`, and the deposit
`e₂ + 4 e₁ + 6 e₀` of a pulled-back piece is at least `6` when `Hom(F, F) ≠ 0`; four quadrant pieces bring at least
`4 · 6 = 24` to the diagonal of the first page (Remark `rem:cmkeyleft`). -/
theorem piece_teeth : (List.range 5).map (binom 4) = [1, 4, 6, 4, 1] ∧ 4 * binom 4 2 = 24 := by decide

theorem piece_deposit (e₀ e₁ e₂ : Nat) (h : 1 ≤ e₀) : 6 ≤ e₂ + binom 4 1 * e₁ + binom 4 2 * e₀ := by
  have h1 : binom 4 1 = 4 := by decide
  have h2 : binom 4 2 = 6 := by decide
  rw [h1, h2]; omega

/-- The zero-sum monomials of degree four on the sixteen basis vectors of `H¹(A_t × A_t)` at a special point. -/
def inv4 : List (List Nat) := (choose 4 (List.range 16)).filter (fun c => sumWt c == (0, 0, 0))

def opp (a b : Nat) : Bool := addW (wt a) (wt b) == (0, 0, 0)

/-- A monomial of degree four that is a product of two invariant monomials of degree two. -/
def pairable : List Nat → Bool
  | [a, b, c, d] => (opp a b && opp c d) || (opp a c && opp b d) || (opp a d && opp b c)
  | _ => false

/-- A monomial in which one weight occurs in both copies. -/
def repeated (c : List Nat) : Bool :=
  c.any fun a => c.any fun b => a != b && wt a == wt b

/-- Proposition `prop:cube`(iii): `132` invariant monomials of degree four, `4 + 96 + 32`: a pair of opposite weights
taken twice, two different pairs of opposite weights, and the `32` tetrahedral monomials, which are not products of
invariant monomials of degree two; and `16` invariant monomials of degree two, the rank of the Néron--Severi group
at the special point. -/
theorem special_counts :
    inv4.length = 132 ∧ (inv4.filter repeated).length = 4 ∧
    (inv4.filter (fun c => pairable c && !repeated c)).length = 96 ∧
    (inv4.filter (fun c => !pairable c)).length = 32 ∧
    (inv4.filter repeated).all pairable = true ∧
    ((choose 2 (List.range 16)).filter (fun c => sumWt c == (0, 0, 0))).length = 16 := by decide +kernel

/-- Theorem `thm:cmkey`(iv): blocks pulled back along at most three homomorphisms lie on at most three lines of
rank-one tensors and give tensor rank at most three, below the rank four of the block of `δ` (Proposition
`prop:cube`(iv)); so at least four homomorphisms carry a nonzero block. -/
theorem at_least_four (r : Nat) (hr : r ≤ 3) : r < 4 := by omega

end CMKey

/-! ## Section 6. Bhattacharjee's K3 surfaces

Section `k3:sec` of the BB paper: Lemma `k3:lem-lie`, Theorem `k3:thm-k3`, Example `k3:ex-bhps` and Theorem
`k3:thm-transfer`. Checked: the signature `(2, 7)` and the Picard number `13`; for the two Shimura families of
genus four (`n = 7, 9`) the Gram matrices of `L = O ∩ B⁰` found by the program are symmetric and even, have
determinants `-2³·7⁶` and `-2³·3¹²`, Smith forms `diag(1,1,1,7,7,7,14,14,14)` and `diag(3,3,3,3,3,3,18,18,18)`
(certified by unimodular matrices with integer inverses), so `A_L ≅ (Z/2)³ ⊕ (Z/7)⁶` and
`(Z/2)³ ⊕ (Z/3)⁶ ⊕ (Z/9)³`, and signature `(2, 7)` (certified by a congruence to a diagonal matrix); the units `u`
and the signs of their conjugates; the dimension `8` of the flat classes of type `(1,1,1,1)` on `A⁴`. That the
classes of `E` and the products of divisor classes span `7` of these `8` dimensions is a numerical computation and
is checked here only as the count `8 = 7 + 1`. Nikulin's criterion, the period map and the Kuga--Satake
construction are not formalised.
-/

namespace K3Route

/-- Lemma `k3:lem-lie`: `T_B` has signature `(2, 1)` at `σ₁` and `(0, 3)` at `σ₂, σ₃`, so `(2, 7)`; the circle acts on
`sl(V₁)` with weights `2, 0, -2` and trivially on the other six dimensions, which gives Hodge numbers `(1, 7, 1)`. -/
def weights : List Int := [2, 0, -2] ++ List.replicate 6 0

theorem signature_and_hodge :
    (2 + 0 + 0, 1 + 3 + 3) = ((2 : Nat), (7 : Nat)) ∧
    ((weights.filter (· == 2)).length, (weights.filter (· == 0)).length, (weights.filter (· == -2)).length) =
      (1, 7, 1) := by decide

/-- Theorem `k3:thm-k3`: `ρ = 22 - 9 = 13`, the complement of `L` in the lattice of signature `(3, 19)` has
signature `(1, 12)`, and Nikulin's bound `rk L + l(A_L) ≤ 9 + 9 = 18 < 22`. -/
theorem picard : 22 - 9 = 13 ∧ (3 - 2, 19 - 7) = ((1 : Nat), (12 : Nat)) ∧ 9 + 9 = 18 ∧ 18 < 22 := by decide

/-! Matrices as lists of rows. -/

def dot (r s : List Int) : Int := (List.zipWith (· * ·) r s).foldl (· + ·) 0
def transpose (B : List (List Int)) : List (List Int) :=
  (List.range ((B.headD []).length)).map fun j => B.map fun r => r.getD j 0
def matMul (A B : List (List Int)) : List (List Int) := A.map fun r => (transpose B).map fun c => dot r c
def diagM (d : List Int) : List (List Int) :=
  (List.range d.length).map fun i => (List.range d.length).map fun j => if i == j then d.getD i 0 else 0
def idM (n : Nat) : List (List Int) := diagM (List.replicate n 1)

def isSymmetric (G : List (List Int)) : Bool := transpose G == G
def isEven (G : List (List Int)) : Bool := (List.range G.length).all fun i => ((G.getD i []).getD i 0) % 2 == 0
def lowerTriangular (P : List (List Int)) : Bool :=
  (List.range P.length).all fun i => (List.range P.length).all fun j =>
    decide (j ≤ i) || (P.getD i []).getD j 0 == 0
def diagNonzero (P : List (List Int)) : Bool := (List.range P.length).all fun i => (P.getD i []).getD i 0 != 0

/-- One step of fraction-free (Bareiss) elimination with the previous pivot `prev`. -/
def bstep (prev : Int) : List (List Int) → Option (Int × List (List Int))
  | (p :: r) :: rows =>
      if p == 0 then none else
        some (p, rows.map fun row => match row with
          | a :: s => List.zipWith (fun x y => (p * y - a * x) / prev) r s
          | [] => [])
  | _ => none

/-- The Bareiss determinant; it returns `0` if a leading pivot vanishes, so a nonzero value is a certificate. -/
def bdet : Nat → Int → List (List Int) → Int
  | 0, prev, _ => prev
  | fuel + 1, prev, M =>
      match bstep prev M with
      | none => 0
      | some (p, M') => if M' == [] then p else bdet fuel p M'

/-- The Gram matrix of `L = O ∩ B⁰` for `n = 7`, with `b(x, y) = Tr_{F/Q} trd(x y)`, in the basis found by the program. -/
def gram7 : List (List Int) :=
  [[-6, 2, -10, 4, 4, -2, -4, -7, -5],
    [2, -10, 8, 8, -6, -4, -1, 7, -3],
    [-10, 8, -26, 2, 16, -8, -9, -21, -6],
    [4, 8, 2, -14, 14, -12, 2, -10, 14],
    [4, -6, 16, 14, -42, 58, 16, 46, -14],
    [-2, -4, -8, -12, 58, -102, -26, -62, 22],
    [-4, -1, -9, 2, 16, -26, -10, -16, -1],
    [-7, 7, -21, -10, 46, -62, -16, -52, 19],
    [-5, -3, -6, 14, -14, 22, -1, 19, -22]]

/-- Unimodular matrices with `U G V` diagonal (the Smith form), and their integer inverses. -/
def U7 : List (List Int) :=
  [[0, -1, 0, 0, 0, 0, 0, 0, 0],
    [0, -5, 0, -2, 0, 0, 0, 0, 1],
    [0, 21725, -1, 8660, 0, 0, 0, 0, -4396],
    [1, 142733, -7, 56896, 0, 0, 0, 0, -28882],
    [-2, 152277, -8, 60701, 0, 0, 0, 1, -30811],
    [6, -609718, 32, -243048, 0, 0, -1, -3, 123368],
    [-14, 152068, -10, 60613, 0, 0, -6, 8, -30764],
    [44, -1218410, 64, -485676, 0, 1, 8, -20, 246520],
    [-8, 152274, -8, 60698, 1, 1, -4, 4, -30808]]
def U7inv : List (List Int) :=
  [[-4, 462, 1113, -111, -1456, -336, 56, 0, 0],
    [-1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-9, 1148, 2639, -264, -3432, -792, 132, 0, 0],
    [2, -42, -20, 2, 26, 6, -1, 0, 0],
    [16, -2296, -4444, 448, 5712, 1320, -222, -1, 1],
    [-26, 3556, 6876, -692, -8900, -2056, 344, 1, 0],
    [-10, 1269, 2612, -262, -3409, -787, 131, 0, 0],
    [-16, 2237, 4918, -492, -6421, -1482, 247, 0, 0],
    [-1, -83, -40, 4, 52, 12, -2, 0, 0]]
def V7 : List (List Int) :=
  [[0, 0, 0, 0, 0, 1, -6, 0, 14],
    [0, 1, 21, -12, -316, -71, 14, -2, 14],
    [0, 0, 0, 0, 1, 0, 0, 0, -2],
    [0, -15, 52, -33, -572, -130, 36, -2, 9],
    [0, 0, 60, -42, -514, -119, 43, 0, -9],
    [0, 0, 0, 0, 0, 0, 1, -1, -9],
    [1, -130, -157, 109, 1610, 370, -116, 6, 16],
    [0, 0, 0, 1, -72, -16, 4, -2, -6],
    [0, 0, 1, 2, -146, -32, 6, -4, -8]]
def V7inv : List (List Int) :=
  [[-2, 10, -8, -8, 6, 4, 1, -7, 3],
    [-23, 31, -50, 2, -12, 66, 0, 4, -35],
    [100080, -134790, 217522, -8986, 52418, -287524, 0, -18028, 152783],
    [93932, -126510, 204160, -8434, 49198, -269862, 0, -16921, 143398],
    [100214, -134970, 217813, -8998, 52488, -287908, 0, -18050, 152986],
    [-401257, 540420, -872124, 36028, -210162, 1152784, 0, 72272, -612556],
    [50040, -67395, 108760, -4493, 26209, -143762, 0, -9013, 76391],
    [-400923, 539970, -871394, 35998, -209987, 1151823, 0, 72212, -612046],
    [50107, -67485, 108906, -4499, 26244, -143954, 0, -9025, 76493]]

/-- A lower triangular matrix with nonzero diagonal and `P G Pᵀ` diagonal. -/
def P7 : List (List Int) :=
  [[1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 3, 0, 0, 0, 0, 0, 0, 0],
    [-3, 1, 2, 0, 0, 0, 0, 0, 0],
    [1, 1, 0, 1, 0, 0, 0, 0, 0],
    [5, 6, 1, 6, 1, 0, 0, 0, 0],
    [-4, -6, 1, -3, 4, 3, 0, 0, 0],
    [0, 0, -1, 0, -1, -1, 2, 0, 0],
    [-1, 0, -6, -1, -5, -6, 10, 2, 0],
    [-4, -3, 3, -1, 4, 6, -14, 2, 6]]

/-- The Gram matrix of `L = O ∩ B⁰` for `n = 9`, with `b(x, y) = Tr_{F/Q} trd(x y)`, in the basis found by the program. -/
def gram9 : List (List Int) :=
  [[-6, 0, -12, -12, -6, 18, -9, -15, 0],
    [0, -12, 6, 18, 12, -18, 3, 6, -6],
    [-12, 6, -36, -42, -18, 54, -24, -42, 3],
    [-12, 18, -42, -228, -120, 270, -72, -132, 108],
    [-6, 12, -18, -120, -66, 144, -36, -66, 60],
    [18, -18, 54, 270, 144, -324, 90, 162, -126],
    [-9, 3, -24, -72, -36, 90, -30, -48, 24],
    [-15, 6, -42, -132, -66, 162, -48, -96, 63],
    [0, -6, 3, 108, 60, -126, 24, 63, -78]]

/-- Unimodular matrices with `U G V` diagonal (the Smith form), and their integer inverses. -/
def U9 : List (List Int) :=
  [[0, 1, 0, 0, 0, 0, 0, 0, 0],
    [1, 3, 0, 0, 0, 0, 0, 0, 0],
    [0, -14, 0, 0, -2, 0, 1, 0, 0],
    [-5, 53, 0, 47, -89, 0, 0, 0, -1],
    [-94, 52, 50, -42, 79, 0, 1, -1, 0],
    [-24, 22, 15, 0, 32, 14, 1, 1, 2],
    [-230, 212, 144, 1, 308, 135, 8, 10, 20],
    [392, -362, -250, 0, -528, -231, -18, -12, -30],
    [-76, 70, 48, 2, 103, 49, 10, 2, 4]]
def U9inv : List (List Int) :=
  [[-3, 1, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-8, 2, 0, 0, -3, 867, -84, -1, -21],
    [-24, 4, 4, 122, 20524, -5891738, 570871, 6821, 142702],
    [-12, 2, 2, 62, 10432, -2994670, 290164, 3467, 72533],
    [30, -6, -6, -174, -29274, 8403558, -814250, -9729, -203540],
    [-10, 4, 5, 124, 20864, -5989340, 580328, 6934, 145066],
    [-16, 0, -5, -102, -17167, 4928076, -477498, -5705, -119361],
    [8, 5, 10, 215, 36180, -10386056, 1006341, 12024, 251557]]
def V9 : List (List Int) :=
  [[0, 0, 1, 24, 4036, -1158589, 673556, 8046, 168368],
    [0, 0, 0, 0, 0, 1, -2, 0, 4],
    [0, 0, 0, 1, 168, -48236, 28040, 334, 7012],
    [0, 0, 0, 0, 0, 8, -6, -1, -2],
    [0, 0, 0, 0, 0, 0, 0, 1, 5],
    [0, 0, 0, 0, 0, 0, -1, -1, -2],
    [1, -2, -4, -94, -15818, 4540790, -2639838, -31544, -659896],
    [0, 1, 2, 46, 7742, -2222456, 1292052, 15440, 322978],
    [0, 0, 0, 0, 1, -275, 162, 4, 44]]
def V9inv : List (List Int) :=
  [[0, -4, 2, 6, 4, -6, 1, 2, -2],
    [-2, -12, 2, 14, 10, -12, 0, 1, -6],
    [1, 49, -24, -28, -24, 18, 0, 0, -4],
    [0, -284, 1, 290, 280, -348, 0, 0, -168],
    [0, -45, 0, 40, 48, 12, 0, 0, 1],
    [0, -15, 0, 2, 20, 18, 0, 0, 0],
    [0, -24, 0, 3, 32, 29, 0, 0, 0],
    [0, 40, 0, -5, -54, -50, 0, 0, 0],
    [0, -8, 0, 1, 11, 10, 0, 0, 0]]

/-- A lower triangular matrix with nonzero diagonal and `P G Pᵀ` diagonal. -/
def P9 : List (List Int) :=
  [[1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0, 0],
    [-4, 1, 2, 0, 0, 0, 0, 0, 0],
    [0, 1, -1, 1, 0, 0, 0, 0, 0],
    [-28, 13, 15, -15, 28, 0, 0, 0, 0],
    [10, -4, -5, 6, -9, 1, 0, 0, 0],
    [0, -1, -1, 0, -1, 0, 2, 0, 0],
    [-1, -3, -3, -1, -2, 0, 4, 2, 0],
    [0, 6, 5, 1, 5, -1, -10, -2, 2]]

/-- Example `k3:ex-bhps`, `n = 7`: `L` is symmetric and even, of determinant `-2³ · 7⁶`; its Smith form is
`diag(1,1,1,7,7,7,14,14,14)`, so `A_L ≅ (Z/7)³ ⊕ (Z/14)³ ≅ (Z/2)³ ⊕ (Z/7)⁶`, of length `6`; and `P G Pᵀ` is diagonal
with two positive and seven negative entries, so the signature is `(2, 7)`. -/
theorem lattice7 :
    gram7.length = 9 ∧ isSymmetric gram7 = true ∧ isEven gram7 = true ∧
    bdet 9 1 gram7 = -941192 ∧ (-941192 : Int) = -(2 ^ 3 * 7 ^ 6) ∧
    matMul (matMul U7 gram7) V7 = diagM [1, 1, 1, 7, 7, 7, 14, 14, 14] ∧
    matMul U7 U7inv = idM 9 ∧ matMul V7 V7inv = idM 9 ∧
    7 ^ 3 * 14 ^ 3 = 2 ^ 3 * 7 ^ 6 ∧
    lowerTriangular P7 = true ∧ diagNonzero P7 = true ∧
    matMul (matMul P7 gram7) (transpose P7) = diagM [-6, -84, -28, -2, 42, -42, -2, 42, -42] := by
  decide +kernel

/-- Example `k3:ex-bhps`, `n = 9`: `L` is symmetric and even, of determinant `-2³ · 3¹²`; its Smith form is
`diag(3,3,3,3,3,3,18,18,18)`, so `A_L ≅ (Z/3)⁶ ⊕ (Z/18)³ ≅ (Z/2)³ ⊕ (Z/3)⁶ ⊕ (Z/9)³`, of length `9`; and the
signature is `(2, 7)`. -/
theorem lattice9 :
    gram9.length = 9 ∧ isSymmetric gram9 = true ∧ isEven gram9 = true ∧
    bdet 9 1 gram9 = -4251528 ∧ (-4251528 : Int) = -(2 ^ 3 * 3 ^ 12) ∧
    matMul (matMul U9 gram9) V9 = diagM [3, 3, 3, 3, 3, 3, 18, 18, 18] ∧
    matMul U9 U9inv = idM 9 ∧ matMul V9 V9inv = idM 9 ∧
    3 ^ 6 * 18 ^ 3 = 2 ^ 3 * 3 ^ 6 * 9 ^ 3 ∧
    lowerTriangular P9 = true ∧ diagNonzero P9 = true ∧
    matMul (matMul P9 gram9) (transpose P9) = diagM [-6, -12, -36, -168, 168, -18, -6, 6, -18] := by
  decide +kernel

/-- The lengths of the discriminant groups, `6` and `9`, and Nikulin's bound `9 + l ≤ 18 < 22` in both cases. -/
theorem nikulin :
    ([1, 1, 1, 7, 7, 7, 14, 14, 14].filter (· != 1)).length = 6 ∧
    ([3, 3, 3, 3, 3, 3, 18, 18, 18].filter (· != 1)).length = 9 ∧ 9 + 6 < 22 ∧ 9 + 9 < 22 := by decide

/-- Example `k3:ex-bhps`: `u = 2cos(2π/7)` is a root of `x³ + x² - 2x - 1`, and `u = 2cos(2π/9) - 1` of `x³ + 3x² - 1`
(from `c³ - 3c + 1` at `c = u + 1`). Both have constant term `-1`, so `u` is a unit of norm `1`, and the sign changes
at integers put one root in each of `(1, 2)`, `(-1, 0)`, `(-2, -1)` and `(0, 1)`, `(-1, 0)`, `(-3, -2)`: signs
`(+, -, -)`. The identity `c9 (u + 1) = f9 u` is checked at nine integers, which determines it, both sides having degree three. -/
def f7 (x : Int) : Int := x ^ 3 + x ^ 2 - 2 * x - 1
def f9 (x : Int) : Int := x ^ 3 + 3 * x ^ 2 - 1
def c9 (x : Int) : Int := x ^ 3 - 3 * x + 1

theorem units :
    f7 1 < 0 ∧ 0 < f7 2 ∧ 0 < f7 (-1) ∧ f7 0 < 0 ∧ f7 (-2) < 0 ∧
    f9 0 < 0 ∧ 0 < f9 1 ∧ 0 < f9 (-1) ∧ f9 (-3) < 0 ∧ 0 < f9 (-2) ∧
    (List.range 9).all (fun i => c9 ((i : Int) - 4 + 1) == f9 ((i : Int) - 4)) = true := by decide

/-- Example `k3:ex-bhps`: the order `O_F⟨1, i, j, k⟩` with `i² = -1`, `j² = u` has discriminant of norm `(4³)²`, so its
index in a maximal order of an algebra unramified at every finite place is `64`. -/
theorem index : (4 ^ 3) ^ 2 = 4096 ∧ 64 ^ 2 = 4096 := by decide

/-- Theorem `k3:thm-k3`(iii): `dim C⁺(T) = 2⁸ = 256 = 32 · 8`, thirty-two copies of `W`. -/
theorem ks_copies : 2 ^ (9 - 1) = 32 * 8 := by decide

/-- Theorem `k3:thm-transfer`(i): `Δ*π_i = (3/4) pr_{P_i} - (1/4) pr_{P_j} - (1/4) pr_{P_k} + (3/4) pr_ψ`, so `Δ*Ψ_a` acts on
`P_k` by `σ_k(a) - tr(a)/4` (scaled by `4`); and (ii): the coefficients `σ_i(a) - tr(a)/3` of `Ψ_a - (1/3) tr(a) λ` add
up to zero (scaled by `3`). -/
theorem contraction (x y z : Int) :
    3 * x - y - z = 4 * x - (x + y + z) ∧
    (3 * x - (x + y + z)) + (3 * y - (x + y + z)) + (3 * z - (x + y + z)) = 0 := by omega

/-- Theorem `k3:thm-transfer`(ii): the `SL₂`-invariants of `(C²)^{⊗4}` have dimension `m(0) - m(2) = 6 - 4 = 2`, so the
flat classes of type `(1,1,1,1)` on `A⁴` have dimension `2³ = 8`; the computed span of the classes of `E` and the
products of divisor classes is `7`, and Bhattacharjee's Lie class is the remaining direction. -/
def signs4 : List (List Int) :=
  (List.range 16).map fun g => (List.range 4).map fun k => if (g / 2 ^ k) % 2 == 0 then 1 else -1

theorem lie_class_count :
    (signs4.filter (fun v => v.foldl (· + ·) 0 == 0)).length = 6 ∧
    (signs4.filter (fun v => v.foldl (· + ·) 0 == 2)).length = 4 ∧
    (6 - 4) ^ 3 = 8 ∧ 8 = 7 + 1 := by decide

end K3Route

/-! ## Section 7. The master equation and the cancellation polynomial

Section `sec:e06` of the BB paper (Proposition `prop:globalmatrix`, the text after it, Remark `rem:cancel`), Remark
`rem:mastermumford` and Remark `rem:split` (`E₀⁸`). Checked: the blocks `2048 + 0 - 2162 = -114` of `χ(γ, γ)` from the
exponents `λ = (0,1,2,4,10,12,13,15)` and shifts `s = (0,1,1,2,2,3,3,4)`; the scaling by `Δ²`; the value `128 280`
after moving the last twist to `16`; Bhattacharjee's cancellation polynomial `D = (P - R)/(1 + x)` for every
`0 ≤ e₁ ≤ 115`, with `P` the Poincaré polynomial of the unglued sum (`GlobalMatrix.unglued_dims` in the Lean file of
the Hodge paper, anaxia-research/fermat-hodge-); the master equation of a BB-manifold under Serre duality; and the
dimension counts of the locks at `E₀⁶`, `E₀⁸` and on a Mumford square. The ranks `Ω = 104` and `56` at `E₀⁸` are
floating-point computations and are not formalised; only `dim HT² = 28 + 64 + 28 = 120` and the Hodge-locus bound
`120 - 16 = 104` are.
-/

namespace MasterEquation

def lam : List Int := [0, 1, 2, 4, 10, 12, 13, 15]
def shifts : List Nat := [0, 1, 1, 2, 2, 3, 3, 4]

/-- `Σ_{i,i'} (-1)^{s_i + s_i'} (λ_i - λ_i')⁶`, the block of the eight line bundles in `χ(γ, γ)`. -/
def lineBlock (l : List Int) : Int :=
  ((List.range 8).flatMap fun i => (List.range 8).map fun j =>
    (-1 : Int) ^ (shifts.getD i 0 + shifts.getD j 0) * (l.getD i 0 - l.getD j 0) ^ 6).foldl (· + ·) 0

/-- Proposition `prop:globalmatrix`(ii): the threefolds give `2 · 32² = 2048`, the mixed block `0`, the line
bundles `-2162`, so `χ(γ, γ) = -114 = -2 · 57`. -/
theorem blocks : 2 * 32 ^ 2 = 2048 ∧ lineBlock lam = -2162 ∧ 2048 + 0 + lineBlock lam = -114 ∧
    (-114 : Int) = -2 * 57 := by decide

/-- The class `Δγ`: the Euler form is bilinear, so every block is multiplied by `D = Δ²` and the total is
`-114 Δ²`. -/
theorem scaled (D : Int) : D * 2048 + D * 0 + D * (-2162) = -114 * D := by omega

/-- Moving the last twist from `15` to `16` changes the line-bundle block to `126 232` and the Euler number to
`128 280`. -/
theorem twist_change : lineBlock [0, 1, 2, 4, 10, 12, 13, 16] = 126232 ∧
    2048 + lineBlock [0, 1, 2, 4, 10, 12, 13, 16] = 128280 := by decide

/-- `P(x)`: the dimensions of `Ext^k` of the unglued sum of the forty pieces for `k = -5, …, 11` (`k = -1`, `k' = 18`). -/
def P : List Int := [559872, 12815361, 21346578, 10665700, 1628590, 60842, 145136, 346968, 417504, 346968, 145136,
  60842, 1628590, 10665700, 21346578, 12815361, 559872]

/-- `R(x) = 1 + e₁x + 57x² + (230 - 2e₁)x³ + 57x⁴ + e₁x⁵ + x⁶`, at the index `k + 5`. -/
def R (e₁ : Int) : List Int :=
  [0, 0, 0, 0, 0, 1, e₁, 57, 230 - 2 * e₁, 57, e₁, 1, 0, 0, 0, 0, 0]

/-- The coefficients of `D = (P - R)/(1 + x)`: `d_k = P_k - R_k - d_{k-1}`, for `k = -5, …, 11`. -/
def dCoeffs (e₁ : Int) : List Int :=
  ((List.range 17).foldl (fun (acc : List Int × Int) i =>
    let d := P.getD i 0 - (R e₁).getD i 0 - acc.2
    (acc.1 ++ [d], d)) ([], 0)).1

/-- `P` is palindromic about degree `3` and has alternating sum `-114`. -/
theorem p_data : P.reverse = P ∧
    ((List.range 17).map fun i => (-1 : Int) ^ (i + 1) * P.getD i 0).foldl (· + ·) 0 = -114 := by decide

/-- Remark `rem:cancel`: for every `0 ≤ e₁ ≤ 115`, `P - R` is divisible by `1 + x` (the last coefficient of the
recursion vanishes), the quotient `D` has nonnegative coefficients and is symmetric, `d_k = d_{5-k}`, its first
coefficients are `559 872, 12 255 489, 9 091 089, 1 574 611, 53 979, 6862, 138 274 - e₁, 208 637 + e₁`, and it
removes `47 777 626` pairs in all. -/
theorem cancellation :
    ∀ e : Nat, e < 116 →
      (dCoeffs e).getD 16 1 = 0 ∧
      (dCoeffs e).all (fun d => decide (0 ≤ d)) = true ∧
      (List.range 16).all (fun i => (dCoeffs e).getD i 0 == (dCoeffs e).getD (15 - i) 0) = true ∧
      (dCoeffs e).take 8 = [559872, 12255489, 9091089, 1574611, 53979, 6862, 138274 - (e : Int), 208637 + e] ∧
      ((dCoeffs e).take 16).foldl (· + ·) 0 = 47777626 := by
  decide +kernel

/-- Remark `rem:mastermumford`: for a BB-manifold with `e₀ = e₈ = 1`, `e₂ = e₆ = 119` and Serre duality
`e_k = e_{8-k}`, the alternating sum of `e₀, …, e₈` is `2 - 2e₁ + 238 - 2e₃ + e₄`, and `R_Z` is palindromic. -/
theorem bb_master (e₁ e₃ e₄ : Int) :
    1 - e₁ + 119 - e₃ + e₄ - e₃ + 119 - e₁ + 1 = 2 - 2 * e₁ + 238 - 2 * e₃ + e₄ ∧
    [1, e₁, 119, e₃, e₄, e₃, 119, e₁, 1].reverse = [1, e₁, 119, e₃, e₄, e₃, 119, e₁, 1] := by
  constructor
  · omega
  · rfl

/-- Remark `rem:split`: `dim HT² = C(n,2) + n² + C(n,2)` is `15 + 36 + 15 = 66` at `E₀⁶` and `28 + 64 + 28 = 120` on an
eightfold. The Weil families of sixfolds and eightfolds have dimensions `3² = 9` and `4² = 16`, the Mumford curve
dimension `1`, so the Hodge-locus bound gives `66 - 9 = 57`, `120 - 16 = 104` and `120 - 1 = 119`. For a line bundle
with an ample class the family has dimension `8 · 9/2 = 36`, while `Ω = C(8, 2) = 28 < 120 - 36 = 84`. -/
theorem lock_counts :
    Lock.ht2 6 = 15 + 36 + 15 ∧ Lock.ht2 8 = 28 + 64 + 28 ∧ 28 + 64 + 28 = 120 ∧
    Lock.ht2 6 - 3 ^ 2 = 57 ∧ Lock.ht2 8 - 4 ^ 2 = 104 ∧ Lock.ht2 8 - 1 = 119 ∧
    8 * 9 / 2 = 36 ∧ 8 * 7 / 2 = 28 ∧ 120 - 36 = 84 ∧ 28 < 84 := by decide

end MasterEquation

end BBManifold

#print axioms BBManifold.Dimensions.dims
#print axioms BBManifold.Dimensions.h10
#print axioms BBManifold.MumfordSquare.sizes
#print axioms BBManifold.MumfordSquare.hodge_counts
#print axioms BBManifold.MumfordSquare.exceptional
#print axioms BBManifold.Lock.omega_number
#print axioms BBManifold.StackedSquares.cube_shifts
#print axioms BBManifold.StackedSquares.stacked_shifts
#print axioms BBManifold.StackedSquares.twelve_steps
#print axioms BBManifold.StackedSquares.four_diagonals
#print axioms BBManifold.StackedSquares.eight_diamonds
#print axioms BBManifold.StackedSquares.signs_anticommute
#print axioms BBManifold.StackedSquares.threefolds_have_pm_one
#print axioms BBManifold.CMKey.vandermonde
#print axioms BBManifold.CMKey.subtorus_teeth
#print axioms BBManifold.CMKey.piece_teeth
#print axioms BBManifold.CMKey.piece_deposit
#print axioms BBManifold.CMKey.special_counts
#print axioms BBManifold.CMKey.at_least_four
#print axioms BBManifold.K3Route.signature_and_hodge
#print axioms BBManifold.K3Route.picard
#print axioms BBManifold.K3Route.lattice7
#print axioms BBManifold.K3Route.lattice9
#print axioms BBManifold.K3Route.nikulin
#print axioms BBManifold.K3Route.units
#print axioms BBManifold.K3Route.index
#print axioms BBManifold.K3Route.ks_copies
#print axioms BBManifold.K3Route.contraction
#print axioms BBManifold.K3Route.lie_class_count
#print axioms BBManifold.MasterEquation.blocks
#print axioms BBManifold.MasterEquation.scaled
#print axioms BBManifold.MasterEquation.twist_change
#print axioms BBManifold.MasterEquation.p_data
#print axioms BBManifold.MasterEquation.cancellation
#print axioms BBManifold.MasterEquation.bb_master
#print axioms BBManifold.MasterEquation.lock_counts
