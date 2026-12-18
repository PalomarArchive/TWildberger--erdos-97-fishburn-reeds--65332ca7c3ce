# Fishburn–Reeds 20-Vertex Convex Unit-Distance Polygon (`Erdos97.erdos_97.variants.three_unit_distance`)

**Author:** Tyler Wildberger  
**License:** Apache-2.0  
**Toolchain:** `leanprover/lean4:v4.36.0` · Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

Unconditional, `sorry`-free, `native_decide`-free Lean 4 proof of Peter C. Fishburn and James A. Reeds's
1992 theorem (*Unit distances between vertices of a convex polygon*, *Computational Geometry* **2** (1992),
81–91), matching `Erdos97.erdos_97.variants.three_unit_distance` in
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/97.lean)
(`FormalConjectures/ErdosProblems/97.lean`) verbatim.

## Theorem Statement

```lean
theorem Erdos97.erdos_97.variants.three_unit_distance :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧ HasNUnitDistanceProperty 3 A
```

## Geometric Construction & Proof Architecture (`FishburnReeds.lean`)

We realize the $10_3$ Desargues bipartite incidence graph across two opposing strictly convex arcs
$A = \{a_0, \dots, a_9\}$ (near $x \approx 0$, bulging leftwards) and $B = \{b_0, \dots, b_9\}$
(near $x \approx 1$, bulging rightwards), giving $|A \cup B| = 20$ vertices in strictly convex
position with 30 unit-distance edges (degree $3$ at every vertex):

1. **Rational Stereographic & Sequential Unit-Circle Intersections (29 Exact Edges):**
   Starting from $b_0 = (1, 0)$ and 8 small-denominator rational stereographic parameters
   $$t_{L_1} = -\frac{917}{10000},\; t_{L_2} = -\frac{863}{10000},\; t_{L_3} = \frac{149}{2500},\;
     t_{P_1} = \frac{1223}{10000},\; t_{P_2} = \frac{109}{1000},\; t_{P_3} = -\frac{451}{2500},\;
     t_{Q_1} = \frac{471}{5000},\; t_{Q_2} = \frac{41}{500},$$
   together with a single scalar parameter $t = t_{Q_3}$ on the unit circle around $L_3$, the first
   29 unit-distance edges hold *identically* for every $t$ by the stereographic identity
   $\left(\frac{1 - t^2}{1 + t^2}\right)^2 + \left(\frac{2t}{1 + t^2}\right)^2 = 1$ and the
   equidistant circle-center formula `unitCenter`.
2. **1D Intermediate Value Theorem Holonomy Root (30th Unit-Distance Edge):**
   Using certified rational interval enclosures (`InBox`) verified purely by `norm_num` and
   `nlinarith` (zero `native_decide`), we prove that on the rational bracket
   $t \in \left[-\frac{2160145352}{10^{10}}, -\frac{2160145351}{10^{10}}\right]$, every `unitCenter`
   chord length satisfies $0 < D^2 < 4$ (establishing `ContinuousOn`) and the 30th-edge holonomy
   function $F(t) = \|L_{\text{ax}}(t) - R_{12}\|^2 - 1$ satisfies $F(t_{\text{lo}}) < 0 < F(t_{\text{hi}})$.
   By `intermediate_value_Icc`, there exists $t^* \in [t_{\text{lo}}, t_{\text{hi}}]$ where $F(t^*) = 0$,
   completing all 30 unit-distance edges.
3. **Hyperplane Separation for `ConvexIndep` & Pairwise Distinctness:**
   For each of the 20 vertices $v_k(t^*)$, an explicit integer linear functional
   $L_k(x, y) = w_{k,x} x + w_{k,y} y$ strictly separates $v_k(t^*)$ from the remaining 19 vertices
   ($L_k(v_m(t^*)) < L_k(v_k(t^*))$ for all $m \neq k$). By `convexHull_min` and
   `convex_halfSpace_le`, `convexHull ℝ (S \ {v_k})` lies inside a closed half-space strictly below
   $L_k(v_k)$, proving both pairwise distinctness (`#S = 20`) and `ConvexIndep S` with pure linear
   arithmetic.

## Verification

```bash
ruby scripts/validate-formalization.rb
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
lake env leanchecker --fresh Solution
```
