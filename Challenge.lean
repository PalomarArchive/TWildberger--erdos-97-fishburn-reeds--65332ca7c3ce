module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card

/-!
# Erdős Problem #97 — Existence of a Convex Planar Point Set with Minimum Unit-Distance Degree at Least Three

Standalone stock-Mathlib challenge specification for `Erdos97.erdos_97.variants.three_unit_distance`,
reusing the existential theorem statement and unit-distance predicates from
`FormalConjectures/ErdosProblems/97.lean` together with the scoped notation `ℝ²` and definition
`EuclideanGeometry.ConvexIndep` from `FormalConjecturesForMathlib/Geometry/2d.lean`
(`google-deepmind/formal-conjectures` at commit `eba4bb653e77d345ced35adab1a25d20ca460701`,
without custom `@[category ...]` attributes), motivated by Fishburn and Reeds (*Unit distances
between vertices of a convex polygon*, *Comput. Geom.* **2** (1992), 81–91).
-/

@[expose] public section

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry

namespace EuclideanGeometry

/-- `ConvexIndep S` means that `S` consists of extremal points of its convex hull,
i.e., the point set encloses a convex shape.
Also known as a "convex-independent set". -/
def ConvexIndep (S : Set ℝ²) : Prop :=
  ∀ a ∈ S, a ∉ convexHull ℝ (S \ {a})

end EuclideanGeometry

open EuclideanGeometry
open Real

namespace Erdos97

/--
A set of points $A$ has n unit distance points at $p$
if there exist at least $n$ other points in $A$ that are at unit distance from $p$.
-/
def HasNUnitDistancePointsAt (n : ℕ) (A : Finset ℝ²) (p : ℝ²) : Prop :=
  (A.filter fun q ↦ dist p q = 1).card ≥ n

/--
A set of points $A$ has n unit distance points on a set of points $B$
if for every point in $B$, there exist at least $n$ other points in $A$ that are at unit distance from it.
-/
def HasNUnitDistancePointsOn (n : ℕ) (A : Finset ℝ²) (B : Finset ℝ²) : Prop :=
  ∀ p ∈ B, HasNUnitDistancePointsAt n A p

/--
A set of points $A$ has n unit distance property
if for every point in $A$, there exist at least $n$ other points in $A$ that are at unit distance from it.
-/
def HasNUnitDistanceProperty (n : ℕ) (A : Finset ℝ²) : Prop :=
  HasNUnitDistancePointsOn n A A

/--
There exists a nonempty finite planar point set `A : Finset ℝ²` in convex position
(`ConvexIndep A`) in which every point has at least three unit-distance neighbors in `A`
(`HasNUnitDistanceProperty 3 A`).

Motivated by Fishburn and Reeds [FiRe92], who exhibited a 20-vertex convex polygon whose
unit-distance graph is 3-regular; following `FormalConjectures/ErdosProblems/97.lean`, this
theorem states the existential lower-bound consequence (`≥ 3` unit-distance neighbors per point)
without specifying vertex count, exact degree `3`, or full unit-distance graph isomorphism.

[FiRe92] Fishburn, P. C. and Reeds, J. A., _Unit distances between vertices of a convex polygon_. Comput. Geom. 2 (1992), 81-91.
-/
theorem erdos_97.variants.three_unit_distance :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧ HasNUnitDistanceProperty 3 A := by
  sorry

end Erdos97
