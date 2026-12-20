# Erdős Problem 97: Existence of a Convex Planar Point Set with Minimum Unit-Distance Degree at Least Three (`Erdos97.erdos_97.variants.three_unit_distance`)

**Author:** Tyler Wildberger  
**License:** Apache-2.0  
**Toolchain:** `leanprover/lean4:v4.36.0` · Stock Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` · `0` `sorry`s · `0` custom axioms · `0` `native_decide`

Unconditional, `sorry`-free, `native_decide`-free Lean `4.36.0` proof over stock Mathlib of the existential theorem `Erdos97.erdos_97.variants.three_unit_distance`, adapted standalone from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/eba4bb653e77d345ced35adab1a25d20ca460701/FormalConjectures/ErdosProblems/97.lean) (`FormalConjectures/ErdosProblems/97.lean` and `FormalConjecturesForMathlib/Geometry/2d.lean` at immutable commit `eba4bb653e77d345ced35adab1a25d20ca460701`) and motivated by Peter C. Fishburn and James A. Reeds (*Unit distances between vertices of a convex polygon*, *Computational Geometry* **2** (1992), 81–91).

## Checked Theorem Statement & Exact Scope

```lean
theorem Erdos97.erdos_97.variants.three_unit_distance :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧ HasNUnitDistanceProperty 3 A
```

- **What the exported theorem states:** There exists a nonempty finite planar point set `A : Finset ℝ²` in convex position (`ConvexIndep A`, i.e., every `a ∈ A` lies outside `convexHull ℝ (A \ {a})`) in which every point `p ∈ A` has **at least three** unit-distance neighbors in `A` (`(A.filter fun q ↦ dist p q = 1).card ≥ 3`).
- **Distinction between the theorem statement and the witness construction:** Fishburn and Reeds (1992) exhibit a $20$-vertex convex polygon whose unit-distance graph is $3$-regular and isomorphic to the bipartite $10_3$ Desargues incidence graph. Following `FormalConjectures/ErdosProblems/97.lean`, the checked Lean declaration `Erdos97.erdos_97.variants.three_unit_distance` states only the existential lower-bound consequence above: it leaves the vertex count ($20$), exact unit-distance degree $3$ (absence of additional unit distances), and full unit-distance graph isomorphism unspecified. In `FishburnReeds.lean`, we construct an explicit $20$-vertex Desargues-inspired witness and certify $30$ bipartite unit-distance pairs forming a **$3$-regular spanning subgraph** of the witness's unit-distance graph, which suffices to prove degree $\ge 3$ at every vertex (`three_neighbors_card_ge`) without proving `dist u v ≠ 1` for unlisted pairs.

## Geometric Witness Construction & Proof Architecture (`FishburnReeds.lean`)

We construct two opposing $10$-vertex convex arcs $A_L = \{v_0(t^*), \dots, v_9(t^*)\}$ (near $x \approx 0$) and $A_R = \{v_{10}(t^*), \dots, v_{19}(t^*)\}$ (near $x \approx 1$), yielding a $20$-vertex set $A = A_L \cup A_R$ in strictly convex position together with $30$ certified bipartite unit-distance pairs modeled on the $10_3$ Desargues incidence graph:

1. **Rational Stereographic Steps, Two-Circle Intersections, and the First 29 Certified Edges on `[tLo, tHi]`:**
   Starting from `ptO = (1, 0)`, eight fixed small-denominator rational stereographic parameters
   $$t_{L_1} = -\frac{917}{10000},\; t_{L_2} = -\frac{863}{10000},\; t_{L_3} = \frac{149}{2500},\;
     t_{P_1} = \frac{1223}{10000},\; t_{P_2} = \frac{109}{1000},\; t_{P_3} = -\frac{451}{2500},\;
     t_{Q_1} = \frac{471}{5000},\; t_{Q_2} = \frac{41}{500},$$
   and one real parameter $t = t_{Q_3}$ on the unit circle around $L_3$ (`ptQ3 t = stepRight ptL3 t`), the remaining vertices are defined sequentially via the equidistant two-circle intersection center `unitCenter u v` (`5` fixed centers `ptS12`, `ptS13`, `ptS23`, `ptT12`, `ptR12` and `5` $t$-dependent centers `ptT13 t`, `ptT23 t`, `ptR13 t`, `ptR23 t`, `ptLax t`).
   - Rather than holding for arbitrary $t \in \mathbb{R}$, the first **29** unit-distance edges are certified **throughout the rational parameter bracket**
     $$t \in [t_{\mathrm{lo}}, t_{\mathrm{hi}}] = \left[-\frac{270018169}{1250000000},\; -\frac{2160145351}{10^{10}}\right] = \left[-\frac{2160145352}{10^{10}},\; -\frac{2160145351}{10^{10}}\right].$$
   - Specifically, $9$ edges (`8` fixed + `1` at `ptQ3 t`) follow from the stereographic identity $\left(\frac{1 - s^2}{1 + s^2}\right)^2 + \left(\frac{2s}{1 + s^2}\right)^2 = 1$ (`stepLeft_sq_dist`, `stepRight_sq_dist`, where $1 + s^2 > 0$). The other $20$ edges (`10` from the $5$ fixed `unitCenter` steps and `10` from the $5$ parameter-dependent `unitCenter` steps) use the algebraic unit-distance lemmas `unitCenter_sq_dist_left` and `unitCenter_sq_dist_right`, which require the squared chord length $D^2 = \mathrm{chordSq}(u, v) = \|v - u\|^2$ to satisfy $0 < D^2 < 4$ so that $\frac{1}{D^2} - \frac{1}{4} \ge 0$ (making $\bigl(\sqrt{1/D^2 - 1/4}\bigr)^2 = 1/D^2 - 1/4$) and $D^2 \neq 0$.
   - Certified rational interval enclosures (`InBox`, verified via `norm_num` and `nlinarith` with zero `native_decide`) establish $0 < \mathrm{chordSq}(u, v) < 4$ at all $5$ fixed centers (`ptS12_cert`..`ptR12_cert`) and uniformly across all $t \in [t_{\mathrm{lo}}, t_{\mathrm{hi}}]$ at all $5$ parameter-dependent centers (`ptT13_uni_cert`..`ptLax_uni_cert`).
2. **Nonvanishing Denominators, Continuity, and 1D Intermediate Value Theorem Root (30th Edge):**
   The same uniform strict lower bounds $0 < \mathrm{chordSq}(u(t), v(t))$ on $[t_{\mathrm{lo}}, t_{\mathrm{hi}}]$ guarantee **nonvanishing denominators** $\mathrm{chordSq}(u(t), v(t)) \neq 0$ in $1 / \mathrm{chordSq}(u(t), v(t))$ at every parameter-dependent `unitCenter` step (`continuousOn_unitCenter`, together with $1 + t^2 \neq 0$ in `continuousOn_stepRight_const`). This proves that the 30th-edge squared-distance holonomy function
   $$F(t) = \mathrm{holonomyF}(t) = \|L_{\mathrm{ax}}(t) - R_{12}\|^2 - 1$$
   is continuous on $[t_{\mathrm{lo}}, t_{\mathrm{hi}}]$ (`continuousOn_holonomyF`). Endpoint interval enclosures certify $F(t_{\mathrm{lo}}) < 0 < F(t_{\mathrm{hi}})$ (`holonomyF_Lo_lt_zero`, `holonomyF_Hi_gt_zero`), so `intermediate_value_Icc` yields $t^* \in [t_{\mathrm{lo}}, t_{\mathrm{hi}}]$ with $F(t^*) = 0$ (`exists_holonomy_root`), certifying all $30$ edges of the $3$-regular spanning subgraph (`bipartite_unit_edges`).
3. **Hyperplane Separation for Pairwise Distinctness & `ConvexIndep`:**
   For each of the $20$ vertices $v_i(t^*)$, an explicit integer linear functional $L_i(x, y) = w_{i,x} x + w_{i,y} y$ strictly separates $v_i(t^*)$ from the other $19$ vertices ($L_i(v_j(t^*)) \le \tau_i < L_i(v_i(t^*))$ for all $j \neq i$). This proves both injectivity of `vertex t* : Fin 20 → Plane` (`vertex_injective`, so each vertex's $3$ certified neighbors in `A` are pairwise distinct, yielding `HasNUnitDistanceProperty 3 A`) and `ConvexIndep A` via `convexHull_min` and `convex_halfSpace_le` (`not_mem_convexHull_of_linear_sep`).

## Intra-Repository Audit & Verification

- **`FormalConjectures` Adaptation & Intra-Repository Checks:** Because `Challenge.lean` and `Solution.lean` build standalone over stock Mathlib (`0` dependency on `FormalConjecturesUtil`), `ℝ²`, `EuclideanGeometry.ConvexIndep`, `HasNUnitDistancePointsAt`, `HasNUnitDistancePointsOn`, `HasNUnitDistanceProperty`, and `Erdos97.erdos_97.variants.three_unit_distance` are inlined from `FormalConjecturesForMathlib/Geometry/2d.lean` and `FormalConjectures/ErdosProblems/97.lean` (commit `eba4bb653e77d345ced35adab1a25d20ca460701`), omitting custom `@[category ...]` attributes. `Solution.lean` uses `rfl` to verify definitional equality with `FishburnReedsProof`'s internal copies, and `Audit.lean` performs an **intra-repository** compile-time check confirming that (1) `Erdos97.erdos_97.variants.three_unit_distance` in `Solution.lean` depends only on `[propext, Classical.choice, Quot.sound]`, and (2) `Solution.lean` shares the exact declaration-block source prefix of `Challenge.lean`.

```bash
ruby scripts/validate-formalization.rb
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
lake env leanchecker --fresh Solution
```
