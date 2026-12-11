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

-- Sections 1 to 7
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
