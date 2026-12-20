module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
import FishburnReeds

/-!
# Proof of `Erdos97.erdos_97.variants.three_unit_distance`

The public definitions and existential theorem statement below match `Challenge.lean` and are
discharged by the 20-vertex Desargues-inspired witness construction in `FishburnReeds.lean`
(which certifies strict convexity via 20 separating hyperplanes and unit-distance degree `≥ 3`
at every vertex via a 30-edge 3-regular spanning subgraph of unit-distance pairs).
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
  have heq_ci : ConvexIndep = FishburnReedsProof.ConvexIndep := rfl
  have heq_p : HasNUnitDistanceProperty = FishburnReedsProof.HasNUnitDistanceProperty := rfl
  rw [heq_ci, heq_p]
  exact FishburnReedsProof.three_unit_distance

end Erdos97
