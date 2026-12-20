module

public import Solution
public meta import Lean.Util.CollectAxioms

/-!
# Intra-Repository Compile-Time Axiom and Declaration-Prefix Audit (`Audit.lean`)

Performs an intra-repository elaboration-time check verifying that:
1. `Erdos97.erdos_97.variants.three_unit_distance` in `Solution.lean` depends solely on standard
   Lean axioms inside `{propext, Classical.choice, Quot.sound}` (with zero `sorryAx` and zero
   `Lean.ofReduceBool` / `native_decide` compiler-trust axioms).
2. This repository's `Challenge.lean` and `Solution.lean` share the exact same declaration block
   (from `scoped[EuclideanGeometry] notation "ℝ²"` through the statement header of
   `Erdos97.erdos_97.variants.three_unit_distance`) via a compile-time `startsWith` prefix check.
-/

@[expose] public section

open Lean Elab Command

run_cmd do
  let axioms ← collectAxioms ``Erdos97.erdos_97.variants.three_unit_distance
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in axioms do
    if ax ∉ allowed then
      throwError m!"Disallowed axiom in Erdos97.erdos_97.variants.three_unit_distance: {ax}"
  let thisFile : System.FilePath := ⟨← getFileName⟩
  let baseDir : System.FilePath := thisFile.parent.getD ⟨"."⟩
  let chalSrc ← IO.FS.readFile (baseDir / "Challenge.lean")
  let solSrc ← IO.FS.readFile (baseDir / "Solution.lean")
  let startTag := "scoped[EuclideanGeometry] notation \"ℝ²\" => EuclideanSpace ℝ (Fin 2)"
  let marker := "    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧ HasNUnitDistanceProperty 3 A := by"
  let chalTail := (chalSrc.splitOn startTag).drop 1
  let solTail := (solSrc.splitOn startTag).drop 1
  match chalTail, solTail with
  | [cBody], [sBody] =>
    match cBody.splitOn marker with
    | prefixPart :: _ =>
      if !(sBody.startsWith (prefixPart ++ marker)) then
        throwError "Solution.lean declaration block diverges from frozen Challenge.lean prefix!"
    | [] => throwError "Marker missing in Challenge.lean"
  | _, _ => throwError "Expected single declaration block in Challenge.lean and Solution.lean"

#print EuclideanGeometry.ConvexIndep
#print Erdos97.HasNUnitDistanceProperty
#check Erdos97.erdos_97.variants.three_unit_distance
#print axioms Erdos97.erdos_97.variants.three_unit_distance
