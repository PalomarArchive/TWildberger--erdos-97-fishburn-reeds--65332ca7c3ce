module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card

/-!
# Erdős Problem #97 — Fishburn–Reeds 20-Vertex Convex Unit-Distance Configuration

Unconditional statement of Fishburn and Reeds's 1992 theorem (*Unit distances between vertices
of a convex polygon*, *Comput. Geom.* 2 (1992), 81–91), matching
`Erdos97.erdos_97.variants.three_unit_distance` in `FormalConjectures/ErdosProblems/97.lean`
(`google-deepmind/formal-conjectures`) verbatim.

This challenge specification imports stock Mathlib exclusively. The scoped notation `ℝ²` and
definition `EuclideanGeometry.ConvexIndep` are copied verbatim from
`FormalConjecturesForMathlib/Geometry/2d.lean`.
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
Fishburn and Reeds [FiRe92] have found a convex polygon on 20 points such that
every vertex has three vertices equidistant from it (and this distance is the same for all vertices).

[FiRe92] Fishburn, P. C. and Reeds, J. A., _Unit distances between vertices of a convex polygon_. Comput. Geom. (1992), 81-91.
-/
theorem erdos_97.variants.three_unit_distance :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧ HasNUnitDistanceProperty 3 A := by
  sorry

end Erdos97
