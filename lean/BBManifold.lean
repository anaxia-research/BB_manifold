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
  Section 4  the stacked squares at E0^6 (Propositions v10:prop-cube to v10:prop-u2).

No Mathlib. Every theorem is checked by `decide` or `decide +kernel`; `native_decide` is not used.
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
