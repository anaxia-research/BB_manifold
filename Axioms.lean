import BBManifold
import Lean

/-!
# Axiom audit

`lake env lean Axioms.lean` checks every theorem whose name lies in the
`BBManifold` namespace, including private and auxiliary ones. It fails if any of
them depends on an axiom other than `propext`, `Classical.choice` and
`Quot.sound`; this also excludes `sorryAx` and `Lean.ofReduceBool`. It then
prints the axioms of the main results individually.
-/

open Lean Elab Command

/-- Collect every theorem in the `BBManifold` namespace and check its axioms. -/
elab "#audit_bb_manifold" : command => do
  let env ← getEnv
  let standard : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let names := env.constants.fold (init := (#[] : Array Name)) fun acc n info =>
    match info with
    | .thmInfo _ => if (`BBManifold).isPrefixOf (privateToUserName n) then acc.push n else acc
    | _ => acc
  if names.isEmpty then
    throwError "no theorem in the BBManifold namespace"
  let mut bad : Array MessageData := #[]
  for n in names do
    let axs ← collectAxioms n
    let extra := axs.filter (fun a => !standard.contains a)
    unless extra.isEmpty do
      bad := bad.push m!"{n}: {extra}"
  unless bad.isEmpty do
    throwError m!"theorems with non-standard axioms:\n{MessageData.joinSep bad.toList "\n"}"
  logInfo m!"{names.size} theorems in the BBManifold namespace checked: each depends at most on propext, Classical.choice and Quot.sound."

#audit_bb_manifold

/-! ## Main results -/

-- Section 1: the closure graph and its minimal sets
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
