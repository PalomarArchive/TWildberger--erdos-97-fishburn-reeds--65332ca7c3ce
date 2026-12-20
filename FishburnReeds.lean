module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Order.IntermediateValue

/-!
# 20-Vertex Desargues-Inspired Convex Unit-Distance Witness (`FishburnReeds.lean`)

Constructs an explicit 20-vertex planar point set in convex position with a certified 30-edge
3-regular spanning subgraph of unit-distance pairs (establishing at least 3 unit-distance neighbors
at every vertex), proving the existential statement `Erdos97.erdos_97.variants.three_unit_distance`
(motivated by Fishburn & Reeds, *Comput. Geom.* **2** (1992), 81–91) with zero `sorry`s and zero
`native_decide` calls.
-/

@[expose] public section

set_option autoImplicit false

namespace FishburnReedsProof

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Verbatim copy of `EuclideanGeometry.ConvexIndep`. -/
def ConvexIndep (S : Set Plane) : Prop :=
  ∀ a ∈ S, a ∉ convexHull ℝ (S \ {a})

/-- Verbatim copy of `Erdos97.HasNUnitDistancePointsAt`. -/
def HasNUnitDistancePointsAt (n : ℕ) (A : Finset Plane) (p : Plane) : Prop :=
  (A.filter fun q ↦ dist p q = 1).card ≥ n

/-- Verbatim copy of `Erdos97.HasNUnitDistancePointsOn`. -/
def HasNUnitDistancePointsOn (n : ℕ) (A : Finset Plane) (B : Finset Plane) : Prop :=
  ∀ p ∈ B, HasNUnitDistancePointsAt n A p

/-- Verbatim copy of `Erdos97.HasNUnitDistanceProperty`. -/
def HasNUnitDistanceProperty (n : ℕ) (A : Finset Plane) : Prop :=
  HasNUnitDistancePointsOn n A A

/-! ## Section 1: Planar Embedding, Stereographic Steps, and Equidistant Circle Centers -/

noncomputable def toPlane (p : ℝ × ℝ) : Plane := !₂[p.1, p.2]

@[simp] lemma toPlane_zero (p : ℝ × ℝ) : (toPlane p) 0 = p.1 := rfl
@[simp] lemma toPlane_one (p : ℝ × ℝ) : (toPlane p) 1 = p.2 := rfl

lemma plane_dist_sq (u v : Plane) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

lemma toPlane_dist_eq_one_iff (p q : ℝ × ℝ) :
    dist (toPlane p) (toPlane q) = 1 ↔ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 1 := by
  constructor
  · intro h
    have h2 : dist (toPlane p) (toPlane q) ^ 2 = 1 := by rw [h]; norm_num
    rwa [plane_dist_sq] at h2
  · intro h
    have hsq : dist (toPlane p) (toPlane q) ^ 2 = 1 ^ 2 := by
      rw [plane_dist_sq, toPlane_zero, toPlane_zero, toPlane_one, toPlane_one, h]
      norm_num
    exact (sq_eq_sq₀ dist_nonneg zero_le_one).mp hsq

noncomputable def stepLeft (c : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (c.1 - (1 - t ^ 2) / (1 + t ^ 2), c.2 + 2 * t / (1 + t ^ 2))

noncomputable def stepRight (c : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (c.1 + (1 - t ^ 2) / (1 + t ^ 2), c.2 + 2 * t / (1 + t ^ 2))

lemma stepLeft_sq_dist (c : ℝ × ℝ) (t : ℝ) :
    ((stepLeft c t).1 - c.1) ^ 2 + ((stepLeft c t).2 - c.2) ^ 2 = 1 := by
  dsimp only [stepLeft]
  have hd : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  field_simp [hd]
  ring

lemma stepRight_sq_dist (c : ℝ × ℝ) (t : ℝ) :
    ((stepRight c t).1 - c.1) ^ 2 + ((stepRight c t).2 - c.2) ^ 2 = 1 := by
  dsimp only [stepRight]
  have hd : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  field_simp [hd]
  ring

noncomputable def chordSq (u v : ℝ × ℝ) : ℝ :=
  (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2

noncomputable def unitCenter (u v : ℝ × ℝ) : ℝ × ℝ :=
  let dx := v.1 - u.1
  let dy := v.2 - u.2
  let h := Real.sqrt (1 / (dx ^ 2 + dy ^ 2) - 1 / 4)
  ((u.1 + v.1) / 2 + h * dy, (u.2 + v.2) / 2 - h * dx)

lemma unitCenter_sq_dist_left {u v : ℝ × ℝ} (hpos : 0 < chordSq u v) (hlt4 : chordSq u v < 4) :
    ((unitCenter u v).1 - u.1) ^ 2 + ((unitCenter u v).2 - u.2) ^ 2 = 1 := by
  dsimp only [unitCenter, chordSq] at hpos hlt4 ⊢
  set D2 : ℝ := (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2
  have hrad_nn : 0 ≤ 1 / D2 - 1 / 4 := by
    rw [sub_nonneg, div_le_div_iff₀ (by norm_num) hpos]
    linarith
  have hsq : Real.sqrt (1 / D2 - 1 / 4) ^ 2 = 1 / D2 - 1 / 4 := Real.sq_sqrt hrad_nn
  have hpoly :
      (((u.1 + v.1) / 2 + Real.sqrt (1 / D2 - 1 / 4) * (v.2 - u.2) - u.1) ^ 2 +
       ((u.2 + v.2) / 2 - Real.sqrt (1 / D2 - 1 / 4) * (v.1 - u.1) - u.2) ^ 2) =
      (Real.sqrt (1 / D2 - 1 / 4) ^ 2 + 1 / 4) * D2 := by
    dsimp only [D2]
    ring
  rw [hpoly, hsq]
  field_simp [hpos.ne']
  ring

lemma unitCenter_sq_dist_right {u v : ℝ × ℝ} (hpos : 0 < chordSq u v) (hlt4 : chordSq u v < 4) :
    ((unitCenter u v).1 - v.1) ^ 2 + ((unitCenter u v).2 - v.2) ^ 2 = 1 := by
  dsimp only [unitCenter, chordSq] at hpos hlt4 ⊢
  set D2 : ℝ := (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2
  have hrad_nn : 0 ≤ 1 / D2 - 1 / 4 := by
    rw [sub_nonneg, div_le_div_iff₀ (by norm_num) hpos]
    linarith
  have hsq : Real.sqrt (1 / D2 - 1 / 4) ^ 2 = 1 / D2 - 1 / 4 := Real.sq_sqrt hrad_nn
  have hpoly :
      (((u.1 + v.1) / 2 + Real.sqrt (1 / D2 - 1 / 4) * (v.2 - u.2) - v.1) ^ 2 +
       ((u.2 + v.2) / 2 - Real.sqrt (1 / D2 - 1 / 4) * (v.1 - u.1) - v.2) ^ 2) =
      (Real.sqrt (1 / D2 - 1 / 4) ^ 2 + 1 / 4) * D2 := by
    dsimp only [D2]
    ring
  rw [hpoly, hsq]
  field_simp [hpos.ne']
  ring

lemma continuousOn_stepRight_const (c : ℝ × ℝ) (s : Set ℝ) :
    ContinuousOn (fun t => stepRight c t) s := by
  have hden : ∀ t ∈ s, (1 : ℝ) + t ^ 2 ≠ 0 := fun t _ => by positivity
  have h1 : ContinuousOn (fun t : ℝ => c.1 + (1 - t ^ 2) / (1 + t ^ 2)) s :=
    continuousOn_const.add ((continuousOn_const.sub (continuousOn_id.pow 2)).div
      (continuousOn_const.add (continuousOn_id.pow 2)) hden)
  have h2 : ContinuousOn (fun t : ℝ => c.2 + 2 * t / (1 + t ^ 2)) s :=
    continuousOn_const.add (((continuousOn_const.mul continuousOn_id)).div
      (continuousOn_const.add (continuousOn_id.pow 2)) hden)
  exact h1.prodMk h2

lemma continuousOn_unitCenter {s : Set ℝ} {u v : ℝ → ℝ × ℝ}
    (hu : ContinuousOn u s) (hv : ContinuousOn v s)
    (hne : ∀ t ∈ s, chordSq (u t) (v t) ≠ 0) :
    ContinuousOn (fun t => unitCenter (u t) (v t)) s := by
  have hdx : ContinuousOn (fun t => (v t).1 - (u t).1) s := hv.fst.sub hu.fst
  have hdy : ContinuousOn (fun t => (v t).2 - (u t).2) s := hv.snd.sub hu.snd
  have hd2 : ContinuousOn (fun t => chordSq (u t) (v t)) s :=
    (hdx.pow 2).add (hdy.pow 2)
  have hh : ContinuousOn (fun t => Real.sqrt (1 / chordSq (u t) (v t) - 1 / 4)) s :=
    Real.continuous_sqrt.comp_continuousOn ((continuousOn_const.div hd2 hne).sub continuousOn_const)
  have hc1 : ContinuousOn (fun t => ((u t).1 + (v t).1) / 2 +
      Real.sqrt (1 / chordSq (u t) (v t) - 1 / 4) * ((v t).2 - (u t).2)) s :=
    ((hu.fst.add hv.fst).div_const 2).add (hh.mul hdy)
  have hc2 : ContinuousOn (fun t => ((u t).2 + (v t).2) / 2 -
      Real.sqrt (1 / chordSq (u t) (v t) - 1 / 4) * ((v t).1 - (u t).1)) s :=
    ((hu.snd.add hv.snd).div_const 2).sub (hh.mul hdx)
  exact hc1.prodMk hc2

/-! ## Section 2: Rational Interval Enclosure Combinators & Hyperplane Separation -/

def InIv (x lo hi : ℝ) : Prop := lo ≤ x ∧ x ≤ hi

def InBox (p : ℝ × ℝ) (xlo xhi ylo yhi : ℝ) : Prop :=
  InIv p.1 xlo xhi ∧ InIv p.2 ylo yhi

lemma inBox_exact {p : ℝ × ℝ} {x y : ℝ} (hp : p = (x, y)) : InBox p x x y y := by
  rw [hp]; exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩

lemma inBox_mono {p : ℝ × ℝ} {xlo xhi ylo yhi xlo' xhi' ylo' yhi' : ℝ}
    (h : InBox p xlo xhi ylo yhi)
    (hx1 : xlo' ≤ xlo) (hx2 : xhi ≤ xhi') (hy1 : ylo' ≤ ylo) (hy2 : yhi ≤ yhi') :
    InBox p xlo' xhi' ylo' yhi' :=
  ⟨⟨le_trans hx1 h.1.1, le_trans h.1.2 hx2⟩, ⟨le_trans hy1 h.2.1, le_trans h.2.2 hy2⟩⟩

lemma sq_inIv_of_bounds {x xlo xhi slo shi : ℝ} (hx : InIv x xlo xhi)
    (hslo : (0 ≤ xlo ∧ slo ≤ xlo ^ 2) ∨ (xhi ≤ 0 ∧ slo ≤ xhi ^ 2) ∨ slo ≤ 0)
    (hhi1 : xlo ^ 2 ≤ shi) (hhi2 : xhi ^ 2 ≤ shi) :
    InIv (x ^ 2) slo shi := by
  rcases hx with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · rcases hslo with ⟨h0, hs⟩ | ⟨h0, hs⟩ | hs
    · nlinarith
    · nlinarith
    · nlinarith [sq_nonneg x]
  · rcases le_or_gt 0 x with hx0 | hx0
    · have : x ≤ |xhi| := le_trans h2 (le_abs_self xhi)
      nlinarith [sq_abs xhi]
    · have : -x ≤ |xlo| := by
        have : -x ≤ -xlo := neg_le_neg h1
        exact le_trans this (neg_le_abs xlo)
      nlinarith [sq_abs xlo]

lemma mul_inIv_of_nonneg {a alo ahi b blo bhi mlo mhi : ℝ}
    (ha0 : 0 ≤ alo) (ha : InIv a alo ahi) (hb : InIv b blo bhi)
    (hlo1 : mlo ≤ alo * blo) (hlo2 : mlo ≤ ahi * blo)
    (hhi1 : alo * bhi ≤ mhi) (hhi2 : ahi * bhi ≤ mhi) :
    InIv (a * b) mlo mhi := by
  rcases ha with ⟨ha1, ha2⟩
  rcases hb with ⟨hb1, hb2⟩
  have ha_nn : 0 ≤ a := le_trans ha0 ha1
  refine ⟨?_, ?_⟩
  · have hab : a * blo ≤ a * b := mul_le_mul_of_nonneg_left hb1 ha_nn
    rcases le_or_gt 0 blo with h | h <;> nlinarith
  · have hab : a * b ≤ a * bhi := mul_le_mul_of_nonneg_left hb2 ha_nn
    rcases le_or_gt 0 bhi with h | h <;> nlinarith

lemma unitCenter_cert {u v : ℝ × ℝ}
    {uxlo uxhi uylo uyhi vxlo vxhi vylo vyhi d2lo d2hi hlo hhi cxlo cxhi cylo cyhi : ℝ}
    (hu : InBox u uxlo uxhi uylo uyhi) (hv : InBox v vxlo vxhi vylo vyhi)
    (hd2_pos : 0 < d2lo) (hd2_lt4 : d2hi < 4)
    (hd2_lo_bound :
      ((0 ≤ vxlo - uxhi ∧ (vxlo - uxhi) ^ 2 + 0 ≤ d2lo) → True) ∧
      ∃ dx2lo dy2lo : ℝ,
        ((0 ≤ vxlo - uxhi ∧ dx2lo ≤ (vxlo - uxhi) ^ 2) ∨
         (vxhi - uxlo ≤ 0 ∧ dx2lo ≤ (vxhi - uxlo) ^ 2) ∨ dx2lo ≤ 0) ∧
        ((0 ≤ vylo - uyhi ∧ dy2lo ≤ (vylo - uyhi) ^ 2) ∨
         (vyhi - uylo ≤ 0 ∧ dy2lo ≤ (vyhi - uylo) ^ 2) ∨ dy2lo ≤ 0) ∧
        d2lo ≤ dx2lo + dy2lo)
    (hd2_hi1 : (vxlo - uxhi) ^ 2 + (vylo - uyhi) ^ 2 ≤ d2hi)
    (hd2_hi2 : (vxlo - uxhi) ^ 2 + (vyhi - uylo) ^ 2 ≤ d2hi)
    (hd2_hi3 : (vxhi - uxlo) ^ 2 + (vylo - uyhi) ^ 2 ≤ d2hi)
    (hd2_hi4 : (vxhi - uxlo) ^ 2 + (vyhi - uylo) ^ 2 ≤ d2hi)
    (hh0 : 0 ≤ hlo) (hh_hi0 : 0 ≤ hhi)
    (hh_lo_sq : hlo ^ 2 ≤ 1 / d2hi - 1 / 4)
    (hh_hi_sq : 1 / d2lo - 1 / 4 ≤ hhi ^ 2)
    (hcx_lo1 : cxlo ≤ (uxlo + vxlo) / 2 + hlo * (vylo - uyhi))
    (hcx_lo2 : cxlo ≤ (uxlo + vxlo) / 2 + hhi * (vylo - uyhi))
    (hcx_hi1 : (uxhi + vxhi) / 2 + hlo * (vyhi - uylo) ≤ cxhi)
    (hcx_hi2 : (uxhi + vxhi) / 2 + hhi * (vyhi - uylo) ≤ cxhi)
    (hcy_lo1 : cylo ≤ (uylo + vylo) / 2 - hlo * (vxhi - uxlo))
    (hcy_lo2 : cylo ≤ (uylo + vylo) / 2 - hhi * (vxhi - uxlo))
    (hcy_hi1 : (uyhi + vyhi) / 2 - hlo * (vxlo - uxhi) ≤ cyhi)
    (hcy_hi2 : (uyhi + vyhi) / 2 - hhi * (vxlo - uxhi) ≤ cyhi) :
    (0 < chordSq u v ∧ chordSq u v < 4) ∧ InBox (unitCenter u v) cxlo cxhi cylo cyhi := by
  have hdx : InIv (v.1 - u.1) (vxlo - uxhi) (vxhi - uxlo) :=
    ⟨sub_le_sub hv.1.1 hu.1.2, sub_le_sub hv.1.2 hu.1.1⟩
  have hdy : InIv (v.2 - u.2) (vylo - uyhi) (vyhi - uylo) :=
    ⟨sub_le_sub hv.2.1 hu.2.2, sub_le_sub hv.2.2 hu.2.1⟩
  obtain ⟨_, dx2lo, dy2lo, hdx2_lo, hdy2_lo, hd2_sum_lo⟩ := hd2_lo_bound
  have hdx2 : InIv ((v.1 - u.1) ^ 2) dx2lo (max ((vxlo - uxhi) ^ 2) ((vxhi - uxlo) ^ 2)) :=
    sq_inIv_of_bounds hdx hdx2_lo (le_max_left _ _) (le_max_right _ _)
  have hdy2 : InIv ((v.2 - u.2) ^ 2) dy2lo (max ((vylo - uyhi) ^ 2) ((vyhi - uylo) ^ 2)) :=
    sq_inIv_of_bounds hdy hdy2_lo (le_max_left _ _) (le_max_right _ _)
  have hd2_iv : InIv (chordSq u v) d2lo d2hi := by
    refine ⟨le_trans hd2_sum_lo (add_le_add hdx2.1 hdy2.1), ?_⟩
    have hmax : max ((vxlo - uxhi) ^ 2) ((vxhi - uxlo) ^ 2) +
        max ((vylo - uyhi) ^ 2) ((vyhi - uylo) ^ 2) ≤ d2hi := by
      rcases max_cases ((vxlo - uxhi) ^ 2) ((vxhi - uxlo) ^ 2) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases max_cases ((vylo - uyhi) ^ 2) ((vyhi - uylo) ^ 2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      linarith
    exact le_trans (add_le_add hdx2.2 hdy2.2) hmax
  have hchord_pos : 0 < chordSq u v := lt_of_lt_of_le hd2_pos hd2_iv.1
  have hchord_lt4 : chordSq u v < 4 := lt_of_le_of_lt hd2_iv.2 hd2_lt4
  have hrad_lo : 1 / d2hi - 1 / 4 ≤ 1 / chordSq u v - 1 / 4 :=
    sub_le_sub_right (one_div_le_one_div_of_le hchord_pos hd2_iv.2) _
  have hrad_hi : 1 / chordSq u v - 1 / 4 ≤ 1 / d2lo - 1 / 4 :=
    sub_le_sub_right (one_div_le_one_div_of_le hd2_pos hd2_iv.1) _
  have hh_iv : InIv (Real.sqrt (1 / chordSq u v - 1 / 4)) hlo hhi := by
    refine ⟨?_, ?_⟩
    · exact Real.le_sqrt_of_sq_le (le_trans hh_lo_sq hrad_lo)
    · exact Real.sqrt_le_iff.mpr ⟨hh_hi0, le_trans hrad_hi hh_hi_sq⟩
  have hhdy : InIv (Real.sqrt (1 / chordSq u v - 1 / 4) * (v.2 - u.2))
      (cxlo - (uxlo + vxlo) / 2) (cxhi - (uxhi + vxhi) / 2) :=
    mul_inIv_of_nonneg hh0 hh_iv hdy (by linarith) (by linarith) (by linarith) (by linarith)
  have hhdx : InIv (Real.sqrt (1 / chordSq u v - 1 / 4) * (v.1 - u.1))
      ((uyhi + vyhi) / 2 - cyhi) ((uylo + vylo) / 2 - cylo) :=
    mul_inIv_of_nonneg hh0 hh_iv hdx (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨⟨hchord_pos, hchord_lt4⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;>
    dsimp only [unitCenter, chordSq] at hhdy hhdx ⊢
  · linarith [hu.1.1, hv.1.1, hhdy.1]
  · linarith [hu.1.2, hv.1.2, hhdy.2]
  · linarith [hu.2.1, hv.2.1, hhdx.2]
  · linarith [hu.2.2, hv.2.2, hhdx.1]

lemma stepRight_neg_inBox {c : ℝ × ℝ} {cx cy t tlo thi xlo xhi ylo yhi : ℝ}
    (hc : c = (cx, cy)) (ht : InIv t tlo thi) (_ht_gt : -1 < tlo) (ht_neg : thi < 0)
    (hxlo : xlo ≤ cx + (1 - tlo ^ 2) / (1 + tlo ^ 2))
    (hxhi : cx + (1 - thi ^ 2) / (1 + thi ^ 2) ≤ xhi)
    (hylo : ylo ≤ cy + 2 * tlo / (1 + thi ^ 2))
    (hyhi : cy + 2 * thi / (1 + tlo ^ 2) ≤ yhi) :
    InBox (stepRight c t) xlo xhi ylo yhi := by
  rcases ht with ⟨ht1, ht2⟩
  rw [hc]
  dsimp only [stepRight]
  have htsq1 : thi ^ 2 ≤ t ^ 2 := by nlinarith
  have htsq2 : t ^ 2 ≤ tlo ^ 2 := by nlinarith
  have h1tlo : 0 < 1 + tlo ^ 2 := by positivity
  have h1thi : 0 < 1 + thi ^ 2 := by positivity
  have h1t : 0 < 1 + t ^ 2 := by positivity
  have hqx1 : (1 - tlo ^ 2) / (1 + tlo ^ 2) ≤ (1 - t ^ 2) / (1 + t ^ 2) := by
    rw [div_le_div_iff₀ h1tlo h1t]; nlinarith
  have hqx2 : (1 - t ^ 2) / (1 + t ^ 2) ≤ (1 - thi ^ 2) / (1 + thi ^ 2) := by
    rw [div_le_div_iff₀ h1t h1thi]; nlinarith
  have hqy1 : 2 * tlo / (1 + thi ^ 2) ≤ 2 * t / (1 + t ^ 2) := by
    rw [div_le_div_iff₀ h1thi h1t]; nlinarith
  have hqy2 : 2 * t / (1 + t ^ 2) ≤ 2 * thi / (1 + tlo ^ 2) := by
    rw [div_le_div_iff₀ h1t h1tlo]; nlinarith
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma box_linear_le {p : ℝ × ℝ} {xlo xhi ylo yhi wx wy c : ℝ}
    (hp : InBox p xlo xhi ylo yhi)
    (h1 : wx * xlo + wy * ylo ≤ c) (h2 : wx * xlo + wy * yhi ≤ c)
    (h3 : wx * xhi + wy * ylo ≤ c) (h4 : wx * xhi + wy * yhi ≤ c) :
    wx * (toPlane p) 0 + wy * (toPlane p) 1 ≤ c := by
  simp only [toPlane_zero, toPlane_one]
  rcases hp with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  rcases le_or_gt 0 wx with hwx | hwx <;> rcases le_or_gt 0 wy with hwy | hwy <;> nlinarith

lemma box_linear_gt {p : ℝ × ℝ} {xlo xhi ylo yhi wx wy c : ℝ}
    (hp : InBox p xlo xhi ylo yhi)
    (h1 : c < wx * xlo + wy * ylo) (h2 : c < wx * xlo + wy * yhi)
    (h3 : c < wx * xhi + wy * ylo) (h4 : c < wx * xhi + wy * yhi) :
    c < wx * (toPlane p) 0 + wy * (toPlane p) 1 := by
  simp only [toPlane_zero, toPlane_one]
  rcases hp with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  rcases le_or_gt 0 wx with hwx | hwx <;> rcases le_or_gt 0 wy with hwy | hwy <;> nlinarith

lemma not_mem_convexHull_of_linear_sep (S : Set Plane) (a : Plane) (wx wy c : ℝ)
    (hother : ∀ b ∈ S \ {a}, wx * b 0 + wy * b 1 ≤ c)
    (hself : c < wx * a 0 + wy * a 1) :
    a ∉ convexHull ℝ (S \ {a}) := by
  have hconv : Convex ℝ {u : Plane | wx * u 0 + wy * u 1 ≤ c} := by
    intro u hu v hv α β hα hβ hαβ
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
    have hrew : wx * (α * u.ofLp 0 + β * v.ofLp 0) + wy * (α * u.ofLp 1 + β * v.ofLp 1) =
        α * (wx * u.ofLp 0 + wy * u.ofLp 1) + β * (wx * v.ofLp 0 + wy * v.ofLp 1) := by ring
    rw [hrew]
    have h1 : α * (wx * u.ofLp 0 + wy * u.ofLp 1) ≤ α * c := mul_le_mul_of_nonneg_left hu hα
    have h2 : β * (wx * v.ofLp 0 + wy * v.ofLp 1) ≤ β * c := mul_le_mul_of_nonneg_left hv hβ
    have h3 : α * c + β * c = c := by rw [← add_mul, hαβ, one_mul]
    linarith
  have hsub : convexHull ℝ (S \ {a}) ⊆ {u : Plane | wx * u 0 + wy * u 1 ≤ c} :=
    convexHull_min hother hconv
  intro hmem
  have hle : wx * a 0 + wy * a 1 ≤ c := hsub hmem
  linarith

/-! ## Section 3: Explicit 20-Point Family and Certified Interval Enclosures -/

def ptO : ℝ × ℝ := (1, 0)
noncomputable def ptL1 : ℝ × ℝ := stepLeft ptO (-917 / 10000 : ℝ)
noncomputable def ptL2 : ℝ × ℝ := stepLeft ptO (-863 / 10000 : ℝ)
noncomputable def ptL3 : ℝ × ℝ := stepLeft ptO (149 / 2500 : ℝ)
noncomputable def ptP1 : ℝ × ℝ := stepRight ptL1 (1223 / 10000 : ℝ)
noncomputable def ptP2 : ℝ × ℝ := stepRight ptL2 (109 / 1000 : ℝ)
noncomputable def ptP3 : ℝ × ℝ := stepRight ptL3 (-451 / 2500 : ℝ)
noncomputable def ptQ1 : ℝ × ℝ := stepRight ptL1 (471 / 5000 : ℝ)
noncomputable def ptQ2 : ℝ × ℝ := stepRight ptL2 (41 / 500 : ℝ)

noncomputable def ptS12 : ℝ × ℝ := unitCenter ptP1 ptP2
noncomputable def ptS13 : ℝ × ℝ := unitCenter ptP1 ptP3
noncomputable def ptS23 : ℝ × ℝ := unitCenter ptP2 ptP3
noncomputable def ptT12 : ℝ × ℝ := unitCenter ptQ1 ptQ2
noncomputable def ptR12 : ℝ × ℝ := unitCenter ptS12 ptT12

noncomputable def ptQ3 (t : ℝ) : ℝ × ℝ := stepRight ptL3 t
noncomputable def ptT13 (t : ℝ) : ℝ × ℝ := unitCenter ptQ1 (ptQ3 t)
noncomputable def ptT23 (t : ℝ) : ℝ × ℝ := unitCenter ptQ2 (ptQ3 t)
noncomputable def ptR13 (t : ℝ) : ℝ × ℝ := unitCenter ptS13 (ptT13 t)
noncomputable def ptR23 (t : ℝ) : ℝ × ℝ := unitCenter ptS23 (ptT23 t)
noncomputable def ptLax (t : ℝ) : ℝ × ℝ := unitCenter (ptR13 t) (ptR23 t)

noncomputable def holonomyF (t : ℝ) : ℝ :=
  ((ptLax t).1 - ptR12.1) ^ 2 + ((ptLax t).2 - ptR12.2) ^ 2 - 1

noncomputable def tLo : ℝ := (-270018169 / 1250000000 : ℝ)
noncomputable def tHi : ℝ := (-2160145351 / 10000000000 : ℝ)

lemma ptO_eq : ptO = ((1 : ℝ), (0 : ℝ)) := rfl
lemma ptO_box24 : InBox ptO (1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) := inBox_exact ptO_eq
lemma ptL1_eq : ptL1 = ((1681778 / 100840889 : ℝ), (-18340000 / 100840889 : ℝ)) := by unfold ptL1 ptO stepLeft; norm_num
lemma ptL1_box24 : InBox ptL1 (1681778 / 100840889 : ℝ) (1681778 / 100840889 : ℝ) (-18340000 / 100840889 : ℝ) (-18340000 / 100840889 : ℝ) := inBox_exact ptL1_eq
lemma ptL2_eq : ptL2 = ((1489538 / 100744769 : ℝ), (-17260000 / 100744769 : ℝ)) := by unfold ptL2 ptO stepLeft; norm_num
lemma ptL2_box24 : InBox ptL2 (1489538 / 100744769 : ℝ) (1489538 / 100744769 : ℝ) (-17260000 / 100744769 : ℝ) (-17260000 / 100744769 : ℝ) := inBox_exact ptL2_eq
lemma ptL3_eq : ptL3 = ((44402 / 6272201 : ℝ), (745000 / 6272201 : ℝ)) := by unfold ptL3 ptO stepLeft; norm_num
lemma ptL3_box24 : InBox ptL3 (44402 / 6272201 : ℝ) (44402 / 6272201 : ℝ) (745000 / 6272201 : ℝ) (745000 / 6272201 : ℝ) := inBox_exact ptL3_eq
lemma ptP1_eq : ptP1 = ((594350090709593 / 602054090709593 : ℝ), (35596263240000 / 602054090709593 : ℝ)) := by rw [ptP1, ptL1_eq]; unfold stepRight; norm_num
lemma ptP1_box24 : InBox ptP1 (594350090709593 / 602054090709593 : ℝ) (594350090709593 / 602054090709593 : ℝ) (35596263240000 / 602054090709593 : ℝ) (35596263240000 / 602054090709593 : ℝ) := inBox_exact ptP1_eq
lemma ptP2_eq : ptP2 = ((101055055600489 / 101941717600489 : ℝ), (4497293582000 / 101941717600489 : ℝ)) := by rw [ptP2, ptL2_eq]; unfold stepRight; norm_num
lemma ptP2_box24 : InBox ptP2 (101055055600489 / 101941717600489 : ℝ) (101055055600489 / 101941717600489 : ℝ) (4497293582000 / 101941717600489 : ℝ) (4497293582000 / 101941717600489 : ℝ) := inBox_exact ptP2_eq
lemma ptP3_eq : ptP3 = ((38212028205601 / 40477028205601 : ℝ), (-9336029510000 / 40477028205601 : ℝ)) := by rw [ptP3, ptL3_eq]; unfold stepRight; norm_num
lemma ptP3_box24 : InBox ptP3 (38212028205601 / 40477028205601 : ℝ) (38212028205601 / 40477028205601 : ℝ) (-9336029510000 / 40477028205601 : ℝ) (-9336029510000 / 40477028205601 : ℝ) := inBox_exact ptP3_eq
lemma ptQ1_eq : ptQ1 = ((2541069118656649 / 2543392868656649 : ℝ), (12392023250000 / 2543392868656649 : ℝ)) := by rw [ptQ1, ptL1_eq]; unfold stepRight; norm_num
lemma ptQ1_box24 : InBox ptQ1 (2541069118656649 / 2543392868656649 : ℝ) (2541069118656649 / 2543392868656649 : ℝ) (12392023250000 / 2543392868656649 : ℝ) (12392023250000 / 2543392868656649 : ℝ) := inBox_exact ptQ1_eq
lemma ptQ2_eq : ptQ2 = ((25391728706689 / 25355544206689 : ℝ), (-213478531000 / 25355544206689 : ℝ)) := by rw [ptQ2, ptL2_eq]; unfold stepRight; norm_num
lemma ptQ2_box24 : InBox ptQ2 (25391728706689 / 25355544206689 : ℝ) (25391728706689 / 25355544206689 : ℝ) (-213478531000 / 25355544206689 : ℝ) (-213478531000 / 25355544206689 : ℝ) := inBox_exact ptQ2_eq

lemma ptS12_cert :
    (0 < chordSq ptP1 ptP2 ∧ chordSq ptP1 ptP2 < 4) ∧
    InBox ptS12 (12302184999258932762637 / 500000000000000000000000 : ℝ) (4920873999703573106251 / 200000000000000000000000 : ℝ) (-21180393751334687621557 / 100000000000000000000000 : ℝ) (-105901968756673438106967 / 500000000000000000000000 : ℝ) :=
  unitCenter_cert (d2lo := (242048571664907676191 / 1000000000000000000000000 : ℝ)) (d2hi := (121024285832453838097 / 500000000000000000000000 : ℝ))
    (hlo := (64274039812914107820071649 / 1000000000000000000000000 : ℝ)) (hhi := (64274039812914107820469989 / 1000000000000000000000000 : ℝ))
    ptP1_box24 ptP2_box24
    (by norm_num) (by norm_num)
    ⟨fun _ => trivial, (63272627274276986431964506384182366064356000000000000 / 3766820424029632487773153059256093452227417694456166614529 : ℝ), (848480876080297433664778306474817273060556310756000000 / 3766820424029632487773153059256093452227417694456166614529 : ℝ), Or.inl ⟨by norm_num, by norm_num⟩, Or.inr (Or.inl ⟨by norm_num, by norm_num⟩), by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma ptS13_cert :
    (0 < chordSq ptP1 ptP3 ∧ chordSq ptP1 ptP3 < 4) ∧
    InBox ptS13 (-12795834154223611662203 / 1000000000000000000000000 : ℝ) (-6397917077111805831091 / 500000000000000000000000 : ℝ) (59971190481581916481961 / 1000000000000000000000000 : ℝ) (59971190481581916481967 / 1000000000000000000000000 : ℝ) :=
  unitCenter_cert (d2lo := (17166465542020748660943 / 200000000000000000000000 : ℝ)) (d2hi := (42916163855051871652359 / 500000000000000000000000 : ℝ))
    (hlo := (1688240351339651469442531 / 500000000000000000000000 : ℝ)) (hhi := (1688240351339651469442563 / 500000000000000000000000 : ℝ))
    ptP1_box24 ptP3_box24
    (by norm_num) (by norm_num)
    ⟨fun _ => trivial, (3828096998647647849756002721483729000000000000000000 / 2054898708784638494343761125942878066938575873426663441 : ℝ), (172548642384824481193545863913150354225285540100000000 / 2054898708784638494343761125942878066938575873426663441 : ℝ), Or.inr (Or.inl ⟨by norm_num, by norm_num⟩), Or.inr (Or.inl ⟨by norm_num, by norm_num⟩), by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma ptS23_cert :
    (0 < chordSq ptP2 ptP3 ∧ chordSq ptP2 ptP3 < 4) ∧
    InBox ptS23 (-329333037309316152349 / 40000000000000000000000 : ℝ) (-4116662966366451904351 / 500000000000000000000000 : ℝ) (74589286077424758152143 / 1000000000000000000000000 : ℝ) (1491785721548495163043 / 20000000000000000000000 : ℝ) :=
  unitCenter_cert (d2lo := (7773007257013762605739 / 100000000000000000000000 : ℝ)) (d2hi := (77730072570137626057393 / 1000000000000000000000000 : ℝ))
    (hlo := (1775882432755853965457863 / 500000000000000000000000 : ℝ)) (hhi := (3551764865511707930915799 / 1000000000000000000000000 : ℝ))
    ptP2_box24 ptP3_box24
    (by norm_num) (by norm_num)
    ⟨fun _ => trivial, (16862472187578732115415566751364000000000000 / 7549793674856260290602292840681423789477925201 : ℝ), (96327217930207385785085053674427399378576000000 / 1275915131050707989111787490075160620421769358969 : ℝ), Or.inr (Or.inl ⟨by norm_num, by norm_num⟩), Or.inr (Or.inl ⟨by norm_num, by norm_num⟩), by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma ptT12_cert :
    (0 < chordSq ptQ1 ptQ2 ∧ chordSq ptQ1 ptQ2 < 4) ∧
    InBox ptT12 (3086808927964229794119 / 200000000000000000000000 : ℝ) (3858511159955287244677 / 250000000000000000000000 : ℝ) (-87602934865407547739259 / 500000000000000000000000 : ℝ) (-175205869730815095477087 / 1000000000000000000000000 : ℝ) :=
  unitCenter_cert (d2lo := (45536696708463114997 / 250000000000000000000000 : ℝ)) (d2hi := (182146786833852459991 / 1000000000000000000000000 : ℝ))
    (hlo := (1481867420688737755213543 / 20000000000000000000000 : ℝ)) (hhi := (18523342758609221940321837 / 250000000000000000000000 : ℝ))
    ptQ1_box24 ptQ2_box24
    (by norm_num) (by norm_num)
    ⟨fun _ => trivial, (22786308589371114687674236328788518739590250000000000 / 4158845349375169745754886341248320310181850021384925275921 : ℝ), (734734008738226587998481205284836822588543453161000000 / 4158845349375169745754886341248320310181850021384925275921 : ℝ), Or.inl ⟨by norm_num, by norm_num⟩, Or.inr (Or.inl ⟨by norm_num, by norm_num⟩), by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma ptR12_cert :
    (0 < chordSq ptS12 ptT12 ∧ chordSq ptS12 ptT12 < 4) ∧
    InBox ptR12 (494929590753752804649229 / 500000000000000000000000 : ℝ) (989859181507505609552397 / 1000000000000000000000000 : ℝ) (49506507855276958210359 / 1000000000000000000000000 : ℝ) (49506507855276958626881 / 1000000000000000000000000 : ℝ) :=
  unitCenter_cert (d2lo := (355878358149786689329 / 250000000000000000000000 : ℝ)) (d2hi := (711756716299573378901 / 500000000000000000000000 : ℝ))
    (hlo := (26499758947690667478554891 / 1000000000000000000000000 : ℝ)) (hhi := (2649975894769066748308013 / 100000000000000000000000 : ℝ))
    ptS12_cert.2 ptT12_cert.2
    (by norm_num) (by norm_num)
    ⟨fun _ => trivial, (21023716796089015748277542296878713311598089 / 250000000000000000000000000000000000000000000000 : ℝ), (20928415084606104598814311604455993465573329 / 15625000000000000000000000000000000000000000000 : ℝ), Or.inr (Or.inl ⟨by norm_num, by norm_num⟩), Or.inl ⟨by norm_num, by norm_num⟩, by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma ptQ3_Lo_eq : ptQ3 tLo = ((9415624535788908582716761 / 10257619055665315595216761 : ℝ), (-3015640264415288642055000 / 10257619055665315595216761 : ℝ)) := by
  rw [ptQ3, ptL3_eq, tLo]; unfold stepRight; norm_num
lemma ptQ3_Lo_box : InBox (ptQ3 tLo) (9415624535788908582716761 / 10257619055665315595216761 : ℝ) (9415624535788908582716761 / 10257619055665315595216761 : ℝ) (-3015640264415288642055000 / 10257619055665315595216761 : ℝ) (-3015640264415288642055000 / 10257619055665315595216761 : ℝ) := inBox_exact ptQ3_Lo_eq
lemma ptT13_Lo_cert :
    (0 < chordSq ptQ1 (ptQ3 tLo) ∧ chordSq ptQ1 (ptQ3 tLo) < 4) ∧
    InBox (ptT13 tLo) (5100931606859394151593 / 1000000000000000000000000 : ℝ) (1275232901714848537903 / 250000000000000000000000 : ℝ) (114384668197114575930359 / 1000000000000000000000000 : ℝ) (57192334098557287965183 / 500000000000000000000000 : ℝ) :=
  unitCenter_cert (d2lo := (19181512011969625350277 / 200000000000000000000000 : ℝ)) (d2hi := (23976890014962031687847 / 250000000000000000000000 : ℝ))
    (hlo := (319009509416816855961689 / 100000000000000000000000 : ℝ)) (hhi := (199380943385510534976059 / 62500000000000000000000 : ℝ))
    ptQ1_box24 ptQ3_Lo_box
    (by norm_num) (by norm_num)
    ⟨fun _ => trivial, (15517636757704369912309650351637806665375326797571283536888451406250000000000 / 2355169608068175973942265519415952895216218791444377387163607296612033102427489 : ℝ), (210360933879223190623794711722599620147828092302361574900940953946912225000000 / 2355169608068175973942265519415952895216218791444377387163607296612033102427489 : ℝ), Or.inr (Or.inl ⟨by norm_num, by norm_num⟩), Or.inr (Or.inl ⟨by norm_num, by norm_num⟩), by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma ptT23_Lo_cert :
    (0 < chordSq ptQ2 (ptQ3 tLo) ∧ chordSq ptQ2 (ptQ3 tLo) < 4) ∧
    InBox (ptT23 tLo) (2110138178532621163481 / 200000000000000000000000 : ℝ) (422027635706524232697 / 40000000000000000000000 : ℝ) (63177190887620896978119 / 500000000000000000000000 : ℝ) (63177190887620896978123 / 500000000000000000000000 : ℝ) :=
  unitCenter_cert (d2lo := (88524957597750580826827 / 1000000000000000000000000 : ℝ)) (d2hi := (8852495759775058082683 / 100000000000000000000000 : ℝ))
    (hlo := (3323589837753366993088963 / 1000000000000000000000000 : ℝ)) (hhi := (3323589837753366993089023 / 1000000000000000000000000 : ℝ))
    ptQ2_box24 ptQ3_Lo_box
    (by norm_num) (by norm_num)
    ⟨fun _ => trivial, (471775606186409966198611554553633545353219901164197142761430289000000000000 / 67645514637673546772699165736575360879486846563629233981530145137304649120241 : ℝ), (5516540708791657006891163369009662435030891858383864263092092307622416000000 / 67645514637673546772699165736575360879486846563629233981530145137304649120241 : ℝ), Or.inr (Or.inl ⟨by norm_num, by norm_num⟩), Or.inr (Or.inl ⟨by norm_num, by norm_num⟩), by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma ptR13_Lo_cert :
    (0 < chordSq ptS13 (ptT13 tLo) ∧ chordSq ptS13 (ptT13 tLo) < 4) ∧
    InBox (ptR13 tLo) (945701110469306029558101 / 1000000000000000000000000 : ℝ) (47285055523465301477961 / 50000000000000000000000 : ℝ) (-225131610534750352740551 / 1000000000000000000000000 : ℝ) (-112565805267375176369779 / 500000000000000000000000 : ℝ) :=
  unitCenter_cert (d2lo := (1640560390902921153803 / 500000000000000000000000 : ℝ)) (d2hi := (820280195451460576903 / 250000000000000000000000 : ℝ))
    (hlo := (17450613370222681129388327 / 1000000000000000000000000 : ℝ)) (hhi := (8725306685111340564702149 / 500000000000000000000000 : ℝ))
    ptS13_cert.2 ptT13_Lo_cert.2
    (by norm_num) (by norm_num)
    ⟨fun _ => trivial, (512470759531316768532594582849072719967601 / 1600000000000000000000000000000000000000000000 : ℝ), (46262914954668270738668879613383144839240401 / 15625000000000000000000000000000000000000000000 : ℝ), Or.inl ⟨by norm_num, by norm_num⟩, Or.inl ⟨by norm_num, by norm_num⟩, by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma ptR23_Lo_cert :
    (0 < chordSq ptS23 (ptT23 tLo) ∧ chordSq ptS23 (ptT23 tLo) < 4) ∧
    InBox (ptR23 tLo) (940826772363216722521691 / 1000000000000000000000000 : ℝ) (470413386181608361261459 / 500000000000000000000000 : ℝ) (-12025291313281510645457 / 50000000000000000000000 : ℝ) (-240505826265630212908011 / 1000000000000000000000000 : ℝ) :=
  unitCenter_cert (d2lo := (1516232210350458086283 / 500000000000000000000000 : ℝ)) (d2hi := (758116105175229043143 / 250000000000000000000000 : ℝ))
    (hlo := (4538135577729058324946071 / 250000000000000000000000 : ℝ)) (hhi := (18152542310916233299802259 / 1000000000000000000000000 : ℝ))
    ptS23_cert.2 ptT23_Lo_cert.2
    (by norm_num) (by norm_num)
    ⟨fun _ => trivial, (352839288096760383584468518124519405935975449 / 1000000000000000000000000000000000000000000000000 : ℝ), (41869142696939934202853888673809901948711121 / 15625000000000000000000000000000000000000000000 : ℝ), Or.inl ⟨by norm_num, by norm_num⟩, Or.inl ⟨by norm_num, by norm_num⟩, by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma ptLax_Lo_cert :
    (0 < chordSq (ptR13 tLo) (ptR23 tLo) ∧ chordSq (ptR13 tLo) (ptR23 tLo) < 4) ∧
    InBox (ptLax tLo) (-2485770462719750450669 / 250000000000000000000000 : ℝ) (-4971540925439500751597 / 500000000000000000000000 : ℝ) (34696017419889227999209 / 500000000000000000000000 : ℝ) (346960174198892280989 / 5000000000000000000000 : ℝ) :=
  unitCenter_cert (d2lo := (130062840656054022779 / 500000000000000000000000 : ℝ)) (d2hi := (260125681312108045649 / 1000000000000000000000000 : ℝ))
    (hlo := (3875022960328057998814807 / 62500000000000000000000 : ℝ)) (hhi := (31000183682624463995941221 / 500000000000000000000000 : ℝ))
    ptR13_Lo_cert.2 ptR23_Lo_cert.2
    (by norm_num) (by norm_num)
    ⟨fun _ => trivial, (23759171972474292605460734913329177599843489 / 1000000000000000000000000000000000000000000000000 : ℝ), (590916273349084382385755215514706848107129 / 2500000000000000000000000000000000000000000000 : ℝ), Or.inr (Or.inl ⟨by norm_num, by norm_num⟩), Or.inr (Or.inl ⟨by norm_num, by norm_num⟩), by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma holonomyF_Lo_lt_zero : holonomyF tLo < 0 := by
  have hL := ptLax_Lo_cert.2
  have hR := ptR12_cert.2
  have hdx : InIv ((ptLax tLo).1 - ptR12.1) (-999802263358384611355073 / 1000000000000000000000000 : ℝ) (-249950565839596152700413 / 250000000000000000000000 : ℝ) :=
    ⟨by linarith [hL.1.1, hR.1.2], by linarith [hL.1.2, hR.1.1]⟩
  have hdy : InIv ((ptLax tLo).2 - ptR12.2) (19885526984501497371537 / 1000000000000000000000000 : ℝ) (19885526984501497987441 / 1000000000000000000000000 : ℝ) :=
    ⟨by linarith [hL.2.1, hR.2.2], by linarith [hL.2.2, hR.2.1]⟩
  have hdx2 : ((ptLax tLo).1 - ptR12.1) ^ 2 ≤ ((-999802263358384611355073 / 1000000000000000000000000 : ℝ)) ^ 2 :=
    (sq_inIv_of_bounds hdx (Or.inr (Or.inl ⟨by norm_num, le_rfl⟩)) le_rfl (by norm_num)).2
  have hdy2 : ((ptLax tLo).2 - ptR12.2) ^ 2 ≤ ((19885526984501497987441 / 1000000000000000000000000 : ℝ)) ^ 2 :=
    (sq_inIv_of_bounds hdy (Or.inl ⟨by norm_num, le_rfl⟩) (by norm_num) le_rfl).2
  have hsum : ((-999802263358384611355073 / 1000000000000000000000000 : ℝ)) ^ 2 + ((19885526984501497987441 / 1000000000000000000000000 : ℝ)) ^ 2 - 1 < 0 := by norm_num
  unfold holonomyF
  linarith

lemma ptQ3_Hi_eq : ptQ3 tHi = ((602599970317396051413725401 / 656487619535482466426225401 : ℝ), (-193000976800353069665255000 / 656487619535482466426225401 : ℝ)) := by
  rw [ptQ3, ptL3_eq, tHi]; unfold stepRight; norm_num
lemma ptQ3_Hi_box : InBox (ptQ3 tHi) (602599970317396051413725401 / 656487619535482466426225401 : ℝ) (602599970317396051413725401 / 656487619535482466426225401 : ℝ) (-193000976800353069665255000 / 656487619535482466426225401 : ℝ) (-193000976800353069665255000 / 656487619535482466426225401 : ℝ) := inBox_exact ptQ3_Hi_eq
lemma ptT13_Hi_cert :
    (0 < chordSq ptQ1 (ptQ3 tHi) ∧ chordSq ptQ1 (ptQ3 tHi) < 4) ∧
    InBox (ptT13 tHi) (2550465803264923219541 / 500000000000000000000000 : ℝ) (2550465803264923219551 / 500000000000000000000000 : ℝ) (114384668194123448509703 / 1000000000000000000000000 : ℝ) (11438466819412344850971 / 100000000000000000000000 : ℝ) :=
  unitCenter_cert (d2lo := (3836302397720484343121 / 40000000000000000000000 : ℝ)) (d2hi := (23976889985753027144507 / 250000000000000000000000 : ℝ))
    (hlo := (3190095096159013511336633 / 1000000000000000000000000 : ℝ)) (hhi := (199380943509938344458543 / 62500000000000000000000 : ℝ))
    ptQ1_box24 ptQ3_Hi_box
    (by norm_num) (by norm_num)
    ⟨fun _ => trivial, (63560240030788157457066898747360636727362924225172563426432044251406250000000000 / 9646774713850872117778919398435826169636709473093817573160427322147054539324736609 : ℝ), (861638384094597841265969051945898309700159956859045803511287036118427640225000000 / 9646774713850872117778919398435826169636709473093817573160427322147054539324736609 : ℝ), Or.inr (Or.inl ⟨by norm_num, by norm_num⟩), Or.inr (Or.inl ⟨by norm_num, by norm_num⟩), by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma ptT23_Hi_cert :
    (0 < chordSq ptQ2 (ptQ3 tHi) ∧ chordSq ptQ2 (ptQ3 tHi) < 4) ∧
    InBox (ptT23 tHi) (10550690893392552508753 / 1000000000000000000000000 : ℝ) (10550690893392552508773 / 1000000000000000000000000 : ℝ) (2527087635612095834891 / 20000000000000000000000 : ℝ) (126354381780604791744559 / 1000000000000000000000000 : ℝ) :=
  unitCenter_cert (d2lo := (22131239371293007885257 / 250000000000000000000000 : ℝ)) (d2hi := (88524957485172031541031 / 1000000000000000000000000 : ℝ))
    (hlo := (664717967982905254011219 / 200000000000000000000000 : ℝ)) (hhi := (830897459978631567514039 / 250000000000000000000000 : ℝ))
    ptQ2_box24 ptQ3_Hi_box
    (by norm_num) (by norm_num)
    ⟨fun _ => trivial, (1932392879129890232345852144843458999404727162937689873677275963409000000000000 / 277076027933037204169590352251242606257675450568235280481873884244091048783329521 : ℝ), (22595750713802566509758100903376181664345068667546926491517221080745255696000000 / 277076027933037204169590352251242606257675450568235280481873884244091048783329521 : ℝ), Or.inr (Or.inl ⟨by norm_num, by norm_num⟩), Or.inr (Or.inl ⟨by norm_num, by norm_num⟩), by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma ptR13_Hi_cert :
    (0 < chordSq ptS13 (ptT13 tHi) ∧ chordSq ptS13 (ptT13 tHi) < 4) ∧
    InBox (ptR13 tHi) (472850555232896406709929 / 500000000000000000000000 : ℝ) (945701110465792813420977 / 1000000000000000000000000 : ℝ) (-225131610546561555304023 / 1000000000000000000000000 : ℝ) (-225131610546561555303013 / 1000000000000000000000000 : ℝ) :=
  unitCenter_cert (d2lo := (3281120781468531340683 / 1000000000000000000000000 : ℝ)) (d2hi := (3281120781468531340689 / 1000000000000000000000000 : ℝ))
    (hlo := (3490122674224082058750217 / 200000000000000000000000 : ℝ)) (hhi := (1090663335695025643360441 / 62500000000000000000000 : ℝ))
    ptS13_cert.2 ptT13_Hi_cert.2
    (by norm_num) (by norm_num)
    ⟨fun _ => trivial, (1251149315215926968348281386529845125306241 / 3906250000000000000000000000000000000000000000 : ℝ), (46262914949582094324802925946517622873020089 / 15625000000000000000000000000000000000000000000 : ℝ), Or.inl ⟨by norm_num, by norm_num⟩, Or.inl ⟨by norm_num, by norm_num⟩, by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma ptR23_Hi_cert :
    (0 < chordSq ptS23 (ptT23 tHi) ∧ chordSq ptS23 (ptT23 tHi) < 4) ∧
    InBox (ptR23 tHi) (470413386185297221675107 / 500000000000000000000000 : ℝ) (470413386185297221675807 / 500000000000000000000000 : ℝ) (-240505826243408667157537 / 1000000000000000000000000 : ℝ) (-1878951767526630212159 / 7812500000000000000000 : ℝ) :=
  unitCenter_cert (d2lo := (18952902633022201487 / 6250000000000000000000 : ℝ)) (d2hi := (3032464421283552237927 / 1000000000000000000000000 : ℝ))
    (hlo := (18152542309171060311003641 / 1000000000000000000000000 : ℝ)) (hhi := (18152542309171060311024611 / 1000000000000000000000000 : ℝ))
    ptS23_cert.2 ptT23_Hi_cert.2
    (by norm_num) (by norm_num)
    ⟨fun _ => trivial, (14113571524966570457280846971329974789507081 / 40000000000000000000000000000000000000000000000 : ℝ), (16747657082246174853060713743804952808361 / 6250000000000000000000000000000000000000000 : ℝ), Or.inl ⟨by norm_num, by norm_num⟩, Or.inl ⟨by norm_num, by norm_num⟩, by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma ptLax_Hi_cert :
    (0 < chordSq (ptR13 tHi) (ptR23 tHi) ∧ chordSq (ptR13 tHi) (ptR23 tHi) < 4) ∧
    InBox (ptLax tHi) (-2485770462721940264657 / 250000000000000000000000 : ℝ) (-2485770462721940186801 / 250000000000000000000000 : ℝ) (34696017419669102098853 / 500000000000000000000000 : ℝ) (34696017419669102205087 / 500000000000000000000000 : ℝ) :=
  unitCenter_cert (d2lo := (130062840079741099837 / 500000000000000000000000 : ℝ)) (d2hi := (260125680159482199769 / 1000000000000000000000000 : ℝ))
    (hlo := (1240007350052414853245177 / 20000000000000000000000 : ℝ)) (hhi := (62000367502620742673581107 / 1000000000000000000000000 : ℝ))
    ptR13_Hi_cert.2 ptR23_Hi_cert.2
    (by norm_num) (by norm_num)
    ⟨fun _ => trivial, (1484948241643879661633644287145945576077721 / 62500000000000000000000000000000000000000000000 : ℝ), (236366508293180125089405890402324269502724241 / 1000000000000000000000000000000000000000000000000 : ℝ), Or.inr (Or.inl ⟨by norm_num, by norm_num⟩), Or.inr (Or.inl ⟨by norm_num, by norm_num⟩), by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma holonomyF_Hi_gt_zero : 0 < holonomyF tHi := by
  have hL := ptLax_Hi_cert.2
  have hR := ptR12_cert.2
  have hdx : InIv ((ptLax tHi).1 - ptR12.1) (-39992090534335734824441 / 40000000000000000000000 : ℝ) (-499901131679196685022831 / 500000000000000000000000 : ℝ) :=
    ⟨by linarith [hL.1.1, hR.1.2], by linarith [hL.1.2, hR.1.1]⟩
  have hdy : InIv ((ptLax tHi).2 - ptR12.2) (795421079362449822833 / 40000000000000000000000 : ℝ) (3977105396812249239963 / 200000000000000000000000 : ℝ) :=
    ⟨by linarith [hL.2.1, hR.2.2], by linarith [hL.2.2, hR.2.1]⟩
  have hdx2 : ((-499901131679196685022831 / 500000000000000000000000 : ℝ)) ^ 2 ≤ ((ptLax tHi).1 - ptR12.1) ^ 2 :=
    (sq_inIv_of_bounds hdx (Or.inr (Or.inl ⟨by norm_num, le_rfl⟩)) le_rfl (by norm_num)).1
  have hdy2 : ((795421079362449822833 / 40000000000000000000000 : ℝ)) ^ 2 ≤ ((ptLax tHi).2 - ptR12.2) ^ 2 :=
    (sq_inIv_of_bounds hdy (Or.inl ⟨by norm_num, le_rfl⟩) (by norm_num) le_rfl).1
  have hsum : 0 < ((-499901131679196685022831 / 500000000000000000000000 : ℝ)) ^ 2 + ((795421079362449822833 / 40000000000000000000000 : ℝ)) ^ 2 - 1 := by norm_num
  unfold holonomyF
  linarith

section UniformInterval
variable {t : ℝ}

lemma ptQ3_uni_box (ht : InIv t tLo tHi) :
    InBox (ptQ3 t) (458957604327 / 500000000000 : ℝ) (28684850273 / 31250000000 : ℝ) (-146995138357 / 500000000000 : ℝ) (-293990276503 / 1000000000000 : ℝ) :=
  stepRight_neg_inBox ptL3_eq ht (by unfold tLo; norm_num) (by unfold tHi; norm_num)
    (by unfold tLo; norm_num) (by unfold tHi; norm_num)
    (by unfold tLo tHi; norm_num) (by unfold tLo tHi; norm_num)

lemma ptT13_uni_cert (ht : InIv t tLo tHi) :
    (0 < chordSq ptQ1 (ptQ3 t) ∧ chordSq ptQ1 (ptQ3 t) < 4) ∧
    InBox (ptT13 t) (1020186177 / 200000000000 : ℝ) (2550466163 / 500000000000 : ℝ) (114384667913 / 1000000000000 : ℝ) (114384668479 / 1000000000000 : ℝ) :=
  unitCenter_cert (d2lo := (9590755993 / 100000000000 : ℝ)) (d2hi := (11988445009 / 125000000000 : ℝ))
    (hlo := (79752377349 / 25000000000 : ℝ)) (hhi := (1595047548191 / 500000000000 : ℝ))
    ptQ1_box24 (ptQ3_uni_box ht)
    (by norm_num) (by norm_num)
    ⟨fun _ => trivial, (41622708177335637767746632289690664351723388941329 / 6317233676106931827333839755079101562500000000000000 : ℝ), (577789705436464597656916803149373053599226720123891809 / 6468847284333498191189851909201000000000000000000000000 : ℝ), Or.inr (Or.inl ⟨by norm_num, by norm_num⟩), Or.inr (Or.inl ⟨by norm_num, by norm_num⟩), by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma ptT23_uni_cert (ht : InIv t tLo tHi) :
    (0 < chordSq ptQ2 (ptQ3 t) ∧ chordSq ptQ2 (ptQ3 t) < 4) ∧
    InBox (ptT23 t) (5275345073 / 500000000000 : ℝ) (10550691643 / 1000000000000 : ℝ) (126354381477 / 1000000000000 : ℝ) (63177191039 / 500000000000 : ℝ) :=
  unitCenter_cert (d2lo := (88524957473 / 1000000000000 : ℝ)) (d2hi := (8852495761 / 100000000000 : ℝ))
    (hlo := (3323589837517 / 1000000000000 : ℝ)) (hhi := (66471796803 / 20000000000 : ℝ))
    ptQ2_box24 (ptQ3_uni_box ht)
    (by norm_num) (by norm_num)
    ⟨fun _ => trivial, (4378671769607927646386977497132845970110753409 / 627835568376328232765959688476562500000000000000 : ℝ), (52429255906997795113732320666086624103472057473489 / 642903622017360110352342721000000000000000000000000 : ℝ), Or.inr (Or.inl ⟨by norm_num, by norm_num⟩), Or.inr (Or.inl ⟨by norm_num, by norm_num⟩), by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma ptR13_uni_cert (ht : InIv t tLo tHi) :
    (0 < chordSq ptS13 (ptT13 t) ∧ chordSq ptS13 (ptT13 t) < 4) ∧
    InBox (ptR13 t) (945701096721 / 1000000000000 : ℝ) (945701124121 / 1000000000000 : ℝ) (-225131625981 / 1000000000000 : ℝ) (-14070724689 / 62500000000 : ℝ) :=
  unitCenter_cert (d2lo := (820280181 / 250000000000 : ℝ)) (d2hi := (82028021 / 25000000000 : ℝ))
    (hlo := (8725306607671 / 500000000000 : ℝ)) (hhi := (1745061352407 / 100000000000 : ℝ))
    ptS13_cert.2 (ptT13_uni_cert ht).2
    (by norm_num) (by norm_num)
    ⟨fun _ => trivial, (80073549717294130569288248571414949222250281 / 250000000000000000000000000000000000000000000000 : ℝ), (2960826526179445115906698247854496849836189089 / 1000000000000000000000000000000000000000000000000 : ℝ), Or.inl ⟨by norm_num, by norm_num⟩, Or.inl ⟨by norm_num, by norm_num⟩, by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma ptR23_uni_cert (ht : InIv t tLo tHi) :
    (0 < chordSq ptS23 (ptT23 t) ∧ chordSq ptS23 (ptT23 t) < 4) ∧
    InBox (ptR23 t) (94082675707 / 100000000000 : ℝ) (14700418557 / 15625000000 : ℝ) (-60126460863 / 250000000000 : ℝ) (-24050580911 / 100000000000 : ℝ) :=
  unitCenter_cert (d2lo := (75811609 / 25000000000 : ℝ)) (d2hi := (1516232241 / 500000000000 : ℝ))
    (hlo := (3630508425461 / 200000000000 : ℝ)) (hhi := (283633476449 / 15625000000 : ℝ))
    ptS23_cert.2 (ptT23_uni_cert ht).2
    (by norm_num) (by norm_num)
    ⟨fun _ => trivial, (88209815011524063984277189153580474452731201 / 250000000000000000000000000000000000000000000000 : ℝ), (1071850040690850346985694195707127153019849 / 400000000000000000000000000000000000000000000 : ℝ), Or.inl ⟨by norm_num, by norm_num⟩, Or.inl ⟨by norm_num, by norm_num⟩, by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma ptLax_uni_cert (ht : InIv t tLo tHi) :
    (0 < chordSq (ptR13 t) (ptR23 t) ∧ chordSq (ptR13 t) (ptR23 t) < 4) ∧
    InBox (ptLax t) (-9947482393 / 1000000000000 : ℝ) (-9938684773 / 1000000000000 : ℝ) (17347367457 / 250000000000 : ℝ) (69394593617 / 1000000000000 : ℝ) :=
  unitCenter_cert (d2lo := (130062197 / 500000000000 : ℝ)) (d2hi := (26012697 / 100000000000 : ℝ))
    (hlo := (62000213777909 / 1000000000000 : ℝ)) (hhi := (62000520789761 / 1000000000000 : ℝ))
    (ptR13_uni_cert ht).2 (ptR23_uni_cert ht).2
    (by norm_num) (by norm_num)
    ⟨fun _ => trivial, (23758888939130119329 / 1000000000000000000000000 : ℝ), (236365506884028230641 / 1000000000000000000000000 : ℝ), Or.inr (Or.inl ⟨by norm_num, by norm_num⟩), Or.inr (Or.inl ⟨by norm_num, by norm_num⟩), by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end UniformInterval

lemma continuousOn_holonomyF : ContinuousOn holonomyF (Set.Icc tLo tHi) := by
  have hQ3 : ContinuousOn ptQ3 (Set.Icc tLo tHi) := continuousOn_stepRight_const ptL3 _
  have hT13 : ContinuousOn ptT13 (Set.Icc tLo tHi) :=
    continuousOn_unitCenter continuousOn_const hQ3 (fun t ht => (ptT13_uni_cert ht).1.1.ne')
  have hT23 : ContinuousOn ptT23 (Set.Icc tLo tHi) :=
    continuousOn_unitCenter continuousOn_const hQ3 (fun t ht => (ptT23_uni_cert ht).1.1.ne')
  have hR13 : ContinuousOn ptR13 (Set.Icc tLo tHi) :=
    continuousOn_unitCenter continuousOn_const hT13 (fun t ht => (ptR13_uni_cert ht).1.1.ne')
  have hR23 : ContinuousOn ptR23 (Set.Icc tLo tHi) :=
    continuousOn_unitCenter continuousOn_const hT23 (fun t ht => (ptR23_uni_cert ht).1.1.ne')
  have hLax : ContinuousOn ptLax (Set.Icc tLo tHi) :=
    continuousOn_unitCenter hR13 hR23 (fun t ht => (ptLax_uni_cert ht).1.1.ne')
  exact (((hLax.fst.sub continuousOn_const).pow 2).add
    ((hLax.snd.sub continuousOn_const).pow 2)).sub continuousOn_const

lemma exists_holonomy_root : ∃ t ∈ Set.Icc tLo tHi, holonomyF t = 0 := by
  have ht_le : tLo ≤ tHi := by unfold tLo tHi; norm_num
  have h0_mem : (0 : ℝ) ∈ Set.Icc (holonomyF tLo) (holonomyF tHi) :=
    ⟨holonomyF_Lo_lt_zero.le, holonomyF_Hi_gt_zero.le⟩
  exact intermediate_value_Icc ht_le continuousOn_holonomyF h0_mem

noncomputable def rawVertex (t : ℝ) (i : Fin 20) : ℝ × ℝ :=
  match i.val with
  | 0 => ptL1
  | 1 => ptL2
  | 2 => ptL3
  | 3 => ptS12
  | 4 => ptS13
  | 5 => ptS23
  | 6 => ptT12
  | 7 => ptT13 t
  | 8 => ptT23 t
  | 9 => ptLax t
  | 10 => ptO
  | 11 => ptP1
  | 12 => ptP2
  | 13 => ptP3
  | 14 => ptQ1
  | 15 => ptQ2
  | 16 => ptQ3 t
  | 17 => ptR12
  | 18 => ptR13 t
  | _ => ptR23 t

noncomputable def vertex (t : ℝ) (i : Fin 20) : Plane := toPlane (rawVertex t i)

lemma rawVertex_box_0 {t : ℝ} (_ht : InIv t tLo tHi) :
    InBox (rawVertex t 0) (4169385099 / 250000000000 : ℝ) (16677540399 / 1000000000000 : ℝ) (-181870669547 / 1000000000000 : ℝ) (-22733833693 / 125000000000 : ℝ) :=
  inBox_mono ptL1_box24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma rawVertex_box_1 {t : ℝ} (_ht : InIv t tLo tHi) :
    InBox (rawVertex t 1) (231019749 / 15625000000 : ℝ) (14785263939 / 1000000000000 : ℝ) (-42831007931 / 250000000000 : ℝ) (-171324031721 / 1000000000000 : ℝ) :=
  inBox_mono ptL2_box24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma rawVertex_box_2 {t : ℝ} (_ht : InIv t tLo tHi) :
    InBox (rawVertex t 2) (7079173641 / 1000000000000 : ℝ) (1769793411 / 250000000000 : ℝ) (118778081249 / 1000000000000 : ℝ) (29694520313 / 250000000000 : ℝ) :=
  inBox_mono ptL3_box24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma rawVertex_box_3 {t : ℝ} (_ht : InIv t tLo tHi) :
    InBox (rawVertex t 3) (24604369997 / 1000000000000 : ℝ) (2460437 / 100000000 : ℝ) (-42360787503 / 200000000000 : ℝ) (-26475492189 / 125000000000 : ℝ) :=
  inBox_mono ptS12_cert.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma rawVertex_box_4 {t : ℝ} (_ht : InIv t tLo tHi) :
    InBox (rawVertex t 4) (-3198958539 / 250000000000 : ℝ) (-12795834153 / 1000000000000 : ℝ) (749639881 / 12500000000 : ℝ) (59971190483 / 1000000000000 : ℝ) :=
  inBox_mono ptS13_cert.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma rawVertex_box_5 {t : ℝ} (_ht : InIv t tLo tHi) :
    InBox (rawVertex t 5) (-4116662967 / 500000000000 : ℝ) (-8233325931 / 1000000000000 : ℝ) (18647321519 / 250000000000 : ℝ) (74589286079 / 1000000000000 : ℝ) :=
  inBox_mono ptS23_cert.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma rawVertex_box_6 {t : ℝ} (_ht : InIv t tLo tHi) :
    InBox (rawVertex t 6) (7717022319 / 500000000000 : ℝ) (15434044641 / 1000000000000 : ℝ) (-43801467433 / 250000000000 : ℝ) (-175205869729 / 1000000000000 : ℝ) :=
  inBox_mono ptT12_cert.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma rawVertex_box_7 {t : ℝ} (ht : InIv t tLo tHi) :
    InBox (rawVertex t 7) (1020186177 / 200000000000 : ℝ) (2550466163 / 500000000000 : ℝ) (114384667913 / 1000000000000 : ℝ) (114384668479 / 1000000000000 : ℝ) :=
  (ptT13_uni_cert ht).2
lemma rawVertex_box_8 {t : ℝ} (ht : InIv t tLo tHi) :
    InBox (rawVertex t 8) (5275345073 / 500000000000 : ℝ) (10550691643 / 1000000000000 : ℝ) (126354381477 / 1000000000000 : ℝ) (63177191039 / 500000000000 : ℝ) :=
  (ptT23_uni_cert ht).2
lemma rawVertex_box_9 {t : ℝ} (ht : InIv t tLo tHi) :
    InBox (rawVertex t 9) (-9947482393 / 1000000000000 : ℝ) (-9938684773 / 1000000000000 : ℝ) (17347367457 / 250000000000 : ℝ) (69394593617 / 1000000000000 : ℝ) :=
  (ptLax_uni_cert ht).2
lemma rawVertex_box_10 {t : ℝ} (_ht : InIv t tLo tHi) :
    InBox (rawVertex t 10) (999999999999 / 1000000000000 : ℝ) (1000000000001 / 1000000000000 : ℝ) (-1 / 1000000000000 : ℝ) (1 / 1000000000000 : ℝ) :=
  inBox_mono ptO_box24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma rawVertex_box_11 {t : ℝ} (_ht : InIv t tLo tHi) :
    InBox (rawVertex t 11) (197440761513 / 200000000000 : ℝ) (61700237973 / 62500000000 : ℝ) (923823327 / 15625000000 : ℝ) (59124692931 / 1000000000000 : ℝ) :=
  inBox_mono ptP1_box24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma rawVertex_box_12 {t : ℝ} (_ht : InIv t tLo tHi) :
    InBox (rawVertex t 12) (991302265441 / 1000000000000 : ℝ) (247825566361 / 250000000000 : ℝ) (275727009 / 6250000000 : ℝ) (44116321443 / 1000000000000 : ℝ) :=
  inBox_mono ptP2_box24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma rawVertex_box_13 {t : ℝ} (_ht : InIv t tLo tHi) :
    InBox (rawVertex t 13) (118005291827 / 125000000000 : ℝ) (944042334619 / 1000000000000 : ℝ) (-230650072991 / 1000000000000 : ℝ) (-57662518247 / 250000000000 : ℝ) :=
  inBox_mono ptP3_box24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma rawVertex_box_14 {t : ℝ} (_ht : InIv t tLo tHi) :
    InBox (rawVertex t 14) (499543179107 / 500000000000 : ℝ) (999086358217 / 1000000000000 : ℝ) (4872241091 / 1000000000000 : ℝ) (2436120547 / 500000000000 : ℝ) :=
  inBox_mono ptQ1_box24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma rawVertex_box_15 {t : ℝ} (_ht : InIv t tLo tHi) :
    InBox (rawVertex t 15) (62589192771 / 62500000000 : ℝ) (1001427084339 / 1000000000000 : ℝ) (-8419402451 / 1000000000000 : ℝ) (-526212653 / 62500000000 : ℝ) :=
  inBox_mono ptQ2_box24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma rawVertex_box_16 {t : ℝ} (ht : InIv t tLo tHi) :
    InBox (rawVertex t 16) (458957604327 / 500000000000 : ℝ) (28684850273 / 31250000000 : ℝ) (-146995138357 / 500000000000 : ℝ) (-293990276503 / 1000000000000 : ℝ) :=
  ptQ3_uni_box ht
lemma rawVertex_box_17 {t : ℝ} (_ht : InIv t tLo tHi) :
    InBox (rawVertex t 17) (494929590753 / 500000000000 : ℝ) (989859181509 / 1000000000000 : ℝ) (24753253927 / 500000000000 : ℝ) (49506507857 / 1000000000000 : ℝ) :=
  inBox_mono ptR12_cert.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma rawVertex_box_18 {t : ℝ} (ht : InIv t tLo tHi) :
    InBox (rawVertex t 18) (945701096721 / 1000000000000 : ℝ) (945701124121 / 1000000000000 : ℝ) (-225131625981 / 1000000000000 : ℝ) (-14070724689 / 62500000000 : ℝ) :=
  (ptR13_uni_cert ht).2
lemma rawVertex_box_19 {t : ℝ} (ht : InIv t tLo tHi) :
    InBox (rawVertex t 19) (94082675707 / 100000000000 : ℝ) (14700418557 / 15625000000 : ℝ) (-60126460863 / 250000000000 : ℝ) (-24050580911 / 100000000000 : ℝ) :=
  (ptR23_uni_cert ht).2

def sepWx (i : Fin 20) : ℝ :=
  match i.val with
  | 0 => (-36598 : ℝ)
  | 1 => (-235177 : ℝ)
  | 2 => (-11970 : ℝ)
  | 3 => (-112120 : ℝ)
  | 4 => (-240716 : ℝ)
  | 5 => (-44993 : ℝ)
  | 6 => (-10547 : ℝ)
  | 7 => (-44189 : ℝ)
  | 8 => (59653 : ℝ)
  | 9 => (-14618 : ℝ)
  | 10 => (13292 : ℝ)
  | 11 => (76848 : ℝ)
  | 12 => (44634 : ℝ)
  | 13 => (15374 : ℝ)
  | 14 => (44116 : ℝ)
  | 15 => (225132 : ℝ)
  | 16 => (-28702 : ℝ)
  | 17 => (15008 : ℝ)
  | 18 => (222231 : ℝ)
  | _ => (63340 : ℝ)

def sepWy (i : Fin 20) : ℝ :=
  match i.val with
  | 0 => (-9170 : ℝ)
  | 1 => (-28230 : ℝ)
  | 2 => (5450 : ℝ)
  | 3 => (-901238 : ℝ)
  | 4 => (-24728 : ℝ)
  | 5 => (15044 : ℝ)
  | 6 => (-1892 : ℝ)
  | 7 => (15312 : ℝ)
  | 8 => (980125 : ℝ)
  | 9 => (4563 : ℝ)
  | 10 => (2341 : ℝ)
  | 11 => (979308 : ℝ)
  | 12 => (9227 : ℝ)
  | 13 => (-4874 : ℝ)
  | 14 => (8698 : ℝ)
  | 15 => (-54299 : ℝ)
  | 16 => (-916222 : ℝ)
  | 17 => (4098 : ℝ)
  | 18 => (-57385 : ℝ)
  | _ => (-26127 : ℝ)

noncomputable def sepThresh (i : Fin 20) : ℝ :=
  match i.val with
  | 0 => (1049586037988397 / 1000000000000 : ℝ)
  | 1 => (2675652784805061 / 2000000000000 : ℝ)
  | 2 => (22498849111317 / 40000000000 : ℝ)
  | 3 => (175082993861519761 / 1000000000000 : ℝ)
  | 4 => (142240611094783 / 125000000000 : ℝ)
  | 5 => (373012824377903 / 250000000000 : ℝ)
  | 6 => (336911525987457 / 2000000000000 : ℝ)
  | 7 => (378998315583677 / 250000000000 : ℝ)
  | 8 => (48262425859385199 / 400000000000 : ℝ)
  | 9 => (922613515718567 / 2000000000000 : ℝ)
  | 10 => (5316652357961157 / 400000000000 : ℝ)
  | 11 => (64579185140678883 / 500000000000 : ℝ)
  | 12 => (8929102329485239 / 200000000000 : ℝ)
  | 13 => (3909299491924693 / 250000000000 : ℝ)
  | 14 => (4411704351910853 / 100000000000 : ℝ)
  | 15 => (90208491023801519 / 400000000000 : ℝ)
  | 16 => (43636758940720543 / 200000000000 : ℝ)
  | 17 => (15058468675142353 / 1000000000000 : ℝ)
  | 18 => (89222920701832063 / 400000000000 : ℝ)
  | _ => (131697497999234087 / 2000000000000 : ℝ)

lemma vertex_sep_self {t : ℝ} (ht : InIv t tLo tHi) (i : Fin 20) :
    sepThresh i < sepWx i * (vertex t i) 0 + sepWy i * (vertex t i) 1 := by
  fin_cases i
  · exact box_linear_gt (rawVertex_box_0 ht) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num)
  · exact box_linear_gt (rawVertex_box_1 ht) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num)
  · exact box_linear_gt (rawVertex_box_2 ht) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num)
  · exact box_linear_gt (rawVertex_box_3 ht) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num)
  · exact box_linear_gt (rawVertex_box_4 ht) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num)
  · exact box_linear_gt (rawVertex_box_5 ht) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num)
  · exact box_linear_gt (rawVertex_box_6 ht) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num)
  · exact box_linear_gt (rawVertex_box_7 ht) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num)
  · exact box_linear_gt (rawVertex_box_8 ht) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num)
  · exact box_linear_gt (rawVertex_box_9 ht) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num)
  · exact box_linear_gt (rawVertex_box_10 ht) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num)
  · exact box_linear_gt (rawVertex_box_11 ht) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num)
  · exact box_linear_gt (rawVertex_box_12 ht) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num)
  · exact box_linear_gt (rawVertex_box_13 ht) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num)
  · exact box_linear_gt (rawVertex_box_14 ht) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num)
  · exact box_linear_gt (rawVertex_box_15 ht) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num)
  · exact box_linear_gt (rawVertex_box_16 ht) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num)
  · exact box_linear_gt (rawVertex_box_17 ht) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num)
  · exact box_linear_gt (rawVertex_box_18 ht) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num)
  · exact box_linear_gt (rawVertex_box_19 ht) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num) (by dsimp [sepThresh, sepWx, sepWy]; norm_num)

lemma vertex_sep_other_0 {t : ℝ} (ht : InIv t tLo tHi) (j : Fin 20) (hne : j ≠ 0) :
    (-36598 : ℝ) * (vertex t j) 0 + (-9170 : ℝ) * (vertex t j) 1 ≤ (1049586037988397 / 1000000000000 : ℝ) := by
  fin_cases j
  · exact (hne rfl).elim
  · exact box_linear_le (rawVertex_box_1 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_2 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_3 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_4 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_5 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_6 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_7 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_8 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_9 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_10 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_11 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_12 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_13 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_14 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_15 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_16 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_17 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_18 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_19 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma vertex_sep_other_1 {t : ℝ} (ht : InIv t tLo tHi) (j : Fin 20) (hne : j ≠ 1) :
    (-235177 : ℝ) * (vertex t j) 0 + (-28230 : ℝ) * (vertex t j) 1 ≤ (2675652784805061 / 2000000000000 : ℝ) := by
  fin_cases j
  · exact box_linear_le (rawVertex_box_0 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (hne rfl).elim
  · exact box_linear_le (rawVertex_box_2 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_3 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_4 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_5 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_6 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_7 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_8 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_9 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_10 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_11 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_12 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_13 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_14 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_15 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_16 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_17 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_18 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_19 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma vertex_sep_other_2 {t : ℝ} (ht : InIv t tLo tHi) (j : Fin 20) (hne : j ≠ 2) :
    (-11970 : ℝ) * (vertex t j) 0 + (5450 : ℝ) * (vertex t j) 1 ≤ (22498849111317 / 40000000000 : ℝ) := by
  fin_cases j
  · exact box_linear_le (rawVertex_box_0 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_1 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (hne rfl).elim
  · exact box_linear_le (rawVertex_box_3 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_4 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_5 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_6 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_7 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_8 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_9 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_10 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_11 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_12 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_13 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_14 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_15 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_16 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_17 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_18 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_19 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma vertex_sep_other_3 {t : ℝ} (ht : InIv t tLo tHi) (j : Fin 20) (hne : j ≠ 3) :
    (-112120 : ℝ) * (vertex t j) 0 + (-901238 : ℝ) * (vertex t j) 1 ≤ (175082993861519761 / 1000000000000 : ℝ) := by
  fin_cases j
  · exact box_linear_le (rawVertex_box_0 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_1 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_2 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (hne rfl).elim
  · exact box_linear_le (rawVertex_box_4 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_5 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_6 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_7 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_8 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_9 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_10 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_11 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_12 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_13 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_14 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_15 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_16 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_17 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_18 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_19 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma vertex_sep_other_4 {t : ℝ} (ht : InIv t tLo tHi) (j : Fin 20) (hne : j ≠ 4) :
    (-240716 : ℝ) * (vertex t j) 0 + (-24728 : ℝ) * (vertex t j) 1 ≤ (142240611094783 / 125000000000 : ℝ) := by
  fin_cases j
  · exact box_linear_le (rawVertex_box_0 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_1 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_2 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_3 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (hne rfl).elim
  · exact box_linear_le (rawVertex_box_5 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_6 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_7 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_8 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_9 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_10 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_11 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_12 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_13 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_14 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_15 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_16 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_17 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_18 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_19 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma vertex_sep_other_5 {t : ℝ} (ht : InIv t tLo tHi) (j : Fin 20) (hne : j ≠ 5) :
    (-44993 : ℝ) * (vertex t j) 0 + (15044 : ℝ) * (vertex t j) 1 ≤ (373012824377903 / 250000000000 : ℝ) := by
  fin_cases j
  · exact box_linear_le (rawVertex_box_0 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_1 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_2 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_3 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_4 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (hne rfl).elim
  · exact box_linear_le (rawVertex_box_6 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_7 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_8 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_9 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_10 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_11 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_12 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_13 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_14 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_15 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_16 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_17 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_18 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_19 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma vertex_sep_other_6 {t : ℝ} (ht : InIv t tLo tHi) (j : Fin 20) (hne : j ≠ 6) :
    (-10547 : ℝ) * (vertex t j) 0 + (-1892 : ℝ) * (vertex t j) 1 ≤ (336911525987457 / 2000000000000 : ℝ) := by
  fin_cases j
  · exact box_linear_le (rawVertex_box_0 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_1 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_2 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_3 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_4 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_5 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (hne rfl).elim
  · exact box_linear_le (rawVertex_box_7 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_8 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_9 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_10 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_11 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_12 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_13 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_14 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_15 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_16 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_17 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_18 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_19 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma vertex_sep_other_7 {t : ℝ} (ht : InIv t tLo tHi) (j : Fin 20) (hne : j ≠ 7) :
    (-44189 : ℝ) * (vertex t j) 0 + (15312 : ℝ) * (vertex t j) 1 ≤ (378998315583677 / 250000000000 : ℝ) := by
  fin_cases j
  · exact box_linear_le (rawVertex_box_0 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_1 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_2 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_3 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_4 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_5 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_6 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (hne rfl).elim
  · exact box_linear_le (rawVertex_box_8 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_9 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_10 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_11 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_12 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_13 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_14 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_15 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_16 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_17 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_18 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_19 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma vertex_sep_other_8 {t : ℝ} (ht : InIv t tLo tHi) (j : Fin 20) (hne : j ≠ 8) :
    (59653 : ℝ) * (vertex t j) 0 + (980125 : ℝ) * (vertex t j) 1 ≤ (48262425859385199 / 400000000000 : ℝ) := by
  fin_cases j
  · exact box_linear_le (rawVertex_box_0 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_1 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_2 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_3 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_4 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_5 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_6 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_7 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (hne rfl).elim
  · exact box_linear_le (rawVertex_box_9 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_10 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_11 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_12 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_13 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_14 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_15 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_16 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_17 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_18 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_19 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma vertex_sep_other_9 {t : ℝ} (ht : InIv t tLo tHi) (j : Fin 20) (hne : j ≠ 9) :
    (-14618 : ℝ) * (vertex t j) 0 + (4563 : ℝ) * (vertex t j) 1 ≤ (922613515718567 / 2000000000000 : ℝ) := by
  fin_cases j
  · exact box_linear_le (rawVertex_box_0 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_1 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_2 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_3 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_4 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_5 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_6 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_7 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_8 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (hne rfl).elim
  · exact box_linear_le (rawVertex_box_10 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_11 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_12 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_13 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_14 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_15 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_16 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_17 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_18 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_19 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma vertex_sep_other_10 {t : ℝ} (ht : InIv t tLo tHi) (j : Fin 20) (hne : j ≠ 10) :
    (13292 : ℝ) * (vertex t j) 0 + (2341 : ℝ) * (vertex t j) 1 ≤ (5316652357961157 / 400000000000 : ℝ) := by
  fin_cases j
  · exact box_linear_le (rawVertex_box_0 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_1 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_2 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_3 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_4 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_5 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_6 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_7 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_8 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_9 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (hne rfl).elim
  · exact box_linear_le (rawVertex_box_11 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_12 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_13 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_14 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_15 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_16 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_17 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_18 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_19 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma vertex_sep_other_11 {t : ℝ} (ht : InIv t tLo tHi) (j : Fin 20) (hne : j ≠ 11) :
    (76848 : ℝ) * (vertex t j) 0 + (979308 : ℝ) * (vertex t j) 1 ≤ (64579185140678883 / 500000000000 : ℝ) := by
  fin_cases j
  · exact box_linear_le (rawVertex_box_0 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_1 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_2 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_3 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_4 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_5 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_6 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_7 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_8 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_9 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_10 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (hne rfl).elim
  · exact box_linear_le (rawVertex_box_12 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_13 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_14 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_15 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_16 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_17 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_18 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_19 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma vertex_sep_other_12 {t : ℝ} (ht : InIv t tLo tHi) (j : Fin 20) (hne : j ≠ 12) :
    (44634 : ℝ) * (vertex t j) 0 + (9227 : ℝ) * (vertex t j) 1 ≤ (8929102329485239 / 200000000000 : ℝ) := by
  fin_cases j
  · exact box_linear_le (rawVertex_box_0 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_1 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_2 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_3 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_4 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_5 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_6 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_7 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_8 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_9 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_10 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_11 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (hne rfl).elim
  · exact box_linear_le (rawVertex_box_13 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_14 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_15 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_16 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_17 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_18 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_19 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma vertex_sep_other_13 {t : ℝ} (ht : InIv t tLo tHi) (j : Fin 20) (hne : j ≠ 13) :
    (15374 : ℝ) * (vertex t j) 0 + (-4874 : ℝ) * (vertex t j) 1 ≤ (3909299491924693 / 250000000000 : ℝ) := by
  fin_cases j
  · exact box_linear_le (rawVertex_box_0 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_1 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_2 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_3 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_4 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_5 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_6 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_7 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_8 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_9 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_10 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_11 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_12 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (hne rfl).elim
  · exact box_linear_le (rawVertex_box_14 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_15 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_16 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_17 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_18 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_19 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma vertex_sep_other_14 {t : ℝ} (ht : InIv t tLo tHi) (j : Fin 20) (hne : j ≠ 14) :
    (44116 : ℝ) * (vertex t j) 0 + (8698 : ℝ) * (vertex t j) 1 ≤ (4411704351910853 / 100000000000 : ℝ) := by
  fin_cases j
  · exact box_linear_le (rawVertex_box_0 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_1 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_2 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_3 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_4 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_5 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_6 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_7 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_8 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_9 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_10 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_11 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_12 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_13 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (hne rfl).elim
  · exact box_linear_le (rawVertex_box_15 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_16 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_17 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_18 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_19 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma vertex_sep_other_15 {t : ℝ} (ht : InIv t tLo tHi) (j : Fin 20) (hne : j ≠ 15) :
    (225132 : ℝ) * (vertex t j) 0 + (-54299 : ℝ) * (vertex t j) 1 ≤ (90208491023801519 / 400000000000 : ℝ) := by
  fin_cases j
  · exact box_linear_le (rawVertex_box_0 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_1 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_2 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_3 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_4 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_5 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_6 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_7 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_8 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_9 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_10 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_11 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_12 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_13 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_14 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (hne rfl).elim
  · exact box_linear_le (rawVertex_box_16 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_17 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_18 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_19 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma vertex_sep_other_16 {t : ℝ} (ht : InIv t tLo tHi) (j : Fin 20) (hne : j ≠ 16) :
    (-28702 : ℝ) * (vertex t j) 0 + (-916222 : ℝ) * (vertex t j) 1 ≤ (43636758940720543 / 200000000000 : ℝ) := by
  fin_cases j
  · exact box_linear_le (rawVertex_box_0 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_1 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_2 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_3 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_4 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_5 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_6 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_7 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_8 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_9 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_10 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_11 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_12 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_13 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_14 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_15 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (hne rfl).elim
  · exact box_linear_le (rawVertex_box_17 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_18 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_19 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma vertex_sep_other_17 {t : ℝ} (ht : InIv t tLo tHi) (j : Fin 20) (hne : j ≠ 17) :
    (15008 : ℝ) * (vertex t j) 0 + (4098 : ℝ) * (vertex t j) 1 ≤ (15058468675142353 / 1000000000000 : ℝ) := by
  fin_cases j
  · exact box_linear_le (rawVertex_box_0 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_1 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_2 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_3 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_4 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_5 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_6 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_7 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_8 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_9 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_10 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_11 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_12 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_13 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_14 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_15 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_16 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (hne rfl).elim
  · exact box_linear_le (rawVertex_box_18 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_19 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma vertex_sep_other_18 {t : ℝ} (ht : InIv t tLo tHi) (j : Fin 20) (hne : j ≠ 18) :
    (222231 : ℝ) * (vertex t j) 0 + (-57385 : ℝ) * (vertex t j) 1 ≤ (89222920701832063 / 400000000000 : ℝ) := by
  fin_cases j
  · exact box_linear_le (rawVertex_box_0 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_1 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_2 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_3 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_4 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_5 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_6 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_7 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_8 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_9 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_10 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_11 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_12 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_13 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_14 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_15 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_16 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_17 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (hne rfl).elim
  · exact box_linear_le (rawVertex_box_19 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma vertex_sep_other_19 {t : ℝ} (ht : InIv t tLo tHi) (j : Fin 20) (hne : j ≠ 19) :
    (63340 : ℝ) * (vertex t j) 0 + (-26127 : ℝ) * (vertex t j) 1 ≤ (131697497999234087 / 2000000000000 : ℝ) := by
  fin_cases j
  · exact box_linear_le (rawVertex_box_0 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_1 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_2 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_3 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_4 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_5 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_6 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_7 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_8 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_9 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_10 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_11 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_12 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_13 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_14 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_15 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_16 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_17 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact box_linear_le (rawVertex_box_18 ht) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (hne rfl).elim

lemma vertex_sep_other {t : ℝ} (ht : InIv t tLo tHi) (i j : Fin 20) (hne : j ≠ i) :
    sepWx i * (vertex t j) 0 + sepWy i * (vertex t j) 1 ≤ sepThresh i := by
  fin_cases i
  · exact vertex_sep_other_0 ht j hne
  · exact vertex_sep_other_1 ht j hne
  · exact vertex_sep_other_2 ht j hne
  · exact vertex_sep_other_3 ht j hne
  · exact vertex_sep_other_4 ht j hne
  · exact vertex_sep_other_5 ht j hne
  · exact vertex_sep_other_6 ht j hne
  · exact vertex_sep_other_7 ht j hne
  · exact vertex_sep_other_8 ht j hne
  · exact vertex_sep_other_9 ht j hne
  · exact vertex_sep_other_10 ht j hne
  · exact vertex_sep_other_11 ht j hne
  · exact vertex_sep_other_12 ht j hne
  · exact vertex_sep_other_13 ht j hne
  · exact vertex_sep_other_14 ht j hne
  · exact vertex_sep_other_15 ht j hne
  · exact vertex_sep_other_16 ht j hne
  · exact vertex_sep_other_17 ht j hne
  · exact vertex_sep_other_18 ht j hne
  · exact vertex_sep_other_19 ht j hne

lemma vertex_injective {t : ℝ} (ht : InIv t tLo tHi) : Function.Injective (vertex t) := by
  intro i j hij
  by_contra hne
  have hgt := vertex_sep_self ht i
  have hle := vertex_sep_other ht i j (Ne.symm hne)
  rw [hij] at hgt
  linarith

lemma bipartite_unit_edges {t : ℝ} (ht : InIv t tLo tHi) (hF : holonomyF t = 0) :
    dist (vertex t 0) (vertex t 10) = 1 ∧ dist (vertex t 0) (vertex t 11) = 1 ∧ dist (vertex t 0) (vertex t 14) = 1 ∧
    dist (vertex t 1) (vertex t 10) = 1 ∧ dist (vertex t 1) (vertex t 12) = 1 ∧ dist (vertex t 1) (vertex t 15) = 1 ∧
    dist (vertex t 2) (vertex t 10) = 1 ∧ dist (vertex t 2) (vertex t 13) = 1 ∧ dist (vertex t 2) (vertex t 16) = 1 ∧
    dist (vertex t 3) (vertex t 11) = 1 ∧ dist (vertex t 3) (vertex t 12) = 1 ∧ dist (vertex t 3) (vertex t 17) = 1 ∧
    dist (vertex t 4) (vertex t 11) = 1 ∧ dist (vertex t 4) (vertex t 13) = 1 ∧ dist (vertex t 4) (vertex t 18) = 1 ∧
    dist (vertex t 5) (vertex t 12) = 1 ∧ dist (vertex t 5) (vertex t 13) = 1 ∧ dist (vertex t 5) (vertex t 19) = 1 ∧
    dist (vertex t 6) (vertex t 14) = 1 ∧ dist (vertex t 6) (vertex t 15) = 1 ∧ dist (vertex t 6) (vertex t 17) = 1 ∧
    dist (vertex t 7) (vertex t 14) = 1 ∧ dist (vertex t 7) (vertex t 16) = 1 ∧ dist (vertex t 7) (vertex t 18) = 1 ∧
    dist (vertex t 8) (vertex t 15) = 1 ∧ dist (vertex t 8) (vertex t 16) = 1 ∧ dist (vertex t 8) (vertex t 19) = 1 ∧
    dist (vertex t 9) (vertex t 17) = 1 ∧ dist (vertex t 9) (vertex t 18) = 1 ∧ dist (vertex t 9) (vertex t 19) = 1 := by
  have sym_sq : ∀ u v : ℝ × ℝ, (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 = 1 →
      (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 = 1 := fun u v h => by linear_combination h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (toPlane_dist_eq_one_iff _ _).mpr (stepLeft_sq_dist _ _)
  · exact (toPlane_dist_eq_one_iff _ _).mpr (sym_sq _ _ (stepRight_sq_dist _ _))
  · exact (toPlane_dist_eq_one_iff _ _).mpr (sym_sq _ _ (stepRight_sq_dist _ _))
  · exact (toPlane_dist_eq_one_iff _ _).mpr (stepLeft_sq_dist _ _)
  · exact (toPlane_dist_eq_one_iff _ _).mpr (sym_sq _ _ (stepRight_sq_dist _ _))
  · exact (toPlane_dist_eq_one_iff _ _).mpr (sym_sq _ _ (stepRight_sq_dist _ _))
  · exact (toPlane_dist_eq_one_iff _ _).mpr (stepLeft_sq_dist _ _)
  · exact (toPlane_dist_eq_one_iff _ _).mpr (sym_sq _ _ (stepRight_sq_dist _ _))
  · exact (toPlane_dist_eq_one_iff _ _).mpr (sym_sq _ _ (stepRight_sq_dist _ _))
  · exact (toPlane_dist_eq_one_iff _ _).mpr (unitCenter_sq_dist_left ptS12_cert.1.1 ptS12_cert.1.2)
  · exact (toPlane_dist_eq_one_iff _ _).mpr (unitCenter_sq_dist_right ptS12_cert.1.1 ptS12_cert.1.2)
  · exact (toPlane_dist_eq_one_iff _ _).mpr (sym_sq _ _ (unitCenter_sq_dist_left ptR12_cert.1.1 ptR12_cert.1.2))
  · exact (toPlane_dist_eq_one_iff _ _).mpr (unitCenter_sq_dist_left ptS13_cert.1.1 ptS13_cert.1.2)
  · exact (toPlane_dist_eq_one_iff _ _).mpr (unitCenter_sq_dist_right ptS13_cert.1.1 ptS13_cert.1.2)
  · exact (toPlane_dist_eq_one_iff _ _).mpr (sym_sq _ _ (unitCenter_sq_dist_left (ptR13_uni_cert ht).1.1 (ptR13_uni_cert ht).1.2))
  · exact (toPlane_dist_eq_one_iff _ _).mpr (unitCenter_sq_dist_left ptS23_cert.1.1 ptS23_cert.1.2)
  · exact (toPlane_dist_eq_one_iff _ _).mpr (unitCenter_sq_dist_right ptS23_cert.1.1 ptS23_cert.1.2)
  · exact (toPlane_dist_eq_one_iff _ _).mpr (sym_sq _ _ (unitCenter_sq_dist_left (ptR23_uni_cert ht).1.1 (ptR23_uni_cert ht).1.2))
  · exact (toPlane_dist_eq_one_iff _ _).mpr (unitCenter_sq_dist_left ptT12_cert.1.1 ptT12_cert.1.2)
  · exact (toPlane_dist_eq_one_iff _ _).mpr (unitCenter_sq_dist_right ptT12_cert.1.1 ptT12_cert.1.2)
  · exact (toPlane_dist_eq_one_iff _ _).mpr (sym_sq _ _ (unitCenter_sq_dist_right ptR12_cert.1.1 ptR12_cert.1.2))
  · exact (toPlane_dist_eq_one_iff _ _).mpr (unitCenter_sq_dist_left (ptT13_uni_cert ht).1.1 (ptT13_uni_cert ht).1.2)
  · exact (toPlane_dist_eq_one_iff _ _).mpr (unitCenter_sq_dist_right (ptT13_uni_cert ht).1.1 (ptT13_uni_cert ht).1.2)
  · exact (toPlane_dist_eq_one_iff _ _).mpr (sym_sq _ _ (unitCenter_sq_dist_right (ptR13_uni_cert ht).1.1 (ptR13_uni_cert ht).1.2))
  · exact (toPlane_dist_eq_one_iff _ _).mpr (unitCenter_sq_dist_left (ptT23_uni_cert ht).1.1 (ptT23_uni_cert ht).1.2)
  · exact (toPlane_dist_eq_one_iff _ _).mpr (unitCenter_sq_dist_right (ptT23_uni_cert ht).1.1 (ptT23_uni_cert ht).1.2)
  · exact (toPlane_dist_eq_one_iff _ _).mpr (sym_sq _ _ (unitCenter_sq_dist_right (ptR23_uni_cert ht).1.1 (ptR23_uni_cert ht).1.2))
  · refine (toPlane_dist_eq_one_iff _ _).mpr ?_
    unfold holonomyF at hF
    change ((ptLax t).1 - ptR12.1) ^ 2 + ((ptLax t).2 - ptR12.2) ^ 2 = 1
    linarith
  · exact (toPlane_dist_eq_one_iff _ _).mpr (unitCenter_sq_dist_left (ptLax_uni_cert ht).1.1 (ptLax_uni_cert ht).1.2)
  · exact (toPlane_dist_eq_one_iff _ _).mpr (unitCenter_sq_dist_right (ptLax_uni_cert ht).1.1 (ptLax_uni_cert ht).1.2)

lemma three_neighbors_card_ge {A : Finset Plane} {p q1 q2 q3 : Plane}
    (hq1 : q1 ∈ A) (hq2 : q2 ∈ A) (hq3 : q3 ∈ A)
    (hd1 : dist p q1 = 1) (hd2 : dist p q2 = 1) (hd3 : dist p q3 = 1)
    (hne12 : q1 ≠ q2) (hne13 : q1 ≠ q3) (hne23 : q2 ≠ q3) :
    HasNUnitDistancePointsAt 3 A p := by
  open Classical in
  have hsub : ({q1, q2, q3} : Finset Plane) ⊆ A.filter (fun q => dist p q = 1) := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hq1, hd1⟩
    · exact Finset.mem_filter.mpr ⟨hq2, hd2⟩
    · exact Finset.mem_filter.mpr ⟨hq3, hd3⟩
  have hcard : ({q1, q2, q3} : Finset Plane).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
      Finset.card_pair hne23]
  unfold HasNUnitDistancePointsAt
  calc
    3 = ({q1, q2, q3} : Finset Plane).card := hcard.symm
    _ ≤ (A.filter (fun q => dist p q = 1)).card := Finset.card_le_card hsub

/-- Existential theorem (`Erdos97.erdos_97.variants.three_unit_distance`): there exists a nonempty
finite planar point set in convex position in which every point has at least three unit-distance
neighbors (witnessed by the 20-vertex Desargues-inspired configuration `A` and its 30-edge
3-regular spanning subgraph of certified unit-distance pairs). -/
theorem three_unit_distance :
    ∃ A : Finset Plane, A.Nonempty ∧ ConvexIndep (A : Set Plane) ∧ HasNUnitDistanceProperty 3 A := by
  open Classical in
  obtain ⟨t, ht_mem, hF⟩ := exists_holonomy_root
  have ht : InIv t tLo tHi := ht_mem
  have hinj : Function.Injective (vertex t) := vertex_injective ht
  let A : Finset Plane := Finset.univ.image (vertex t)
  have hmem_v : ∀ i : Fin 20, vertex t i ∈ A := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨A, ⟨vertex t 0, hmem_v 0⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    refine not_mem_convexHull_of_linear_sep (A : Set Plane) (vertex t i)
      (sepWx i) (sepWy i) (sepThresh i) ?_ (vertex_sep_self ht i)
    rintro b ⟨hbA, hba⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hbA)
    have hji : j ≠ i := fun h => hba (congrArg (vertex t) h)
    exact vertex_sep_other ht i j hji
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨e00, e01, e02, e10, e11, e12, e20, e21, e22, e30, e31, e32,
            e40, e41, e42, e50, e51, e52, e60, e61, e62, e70, e71, e72,
            e80, e81, e82, e90, e91, e92⟩ := bipartite_unit_edges ht hF
    have hne : ∀ u v : Fin 20, u ≠ v → vertex t u ≠ vertex t v := fun u v h => hinj.ne h
    fin_cases i
    · exact three_neighbors_card_ge (hmem_v 10) (hmem_v 11) (hmem_v 14)
        e00 e01 e02
        (hne 10 11 (by decide)) (hne 10 14 (by decide)) (hne 11 14 (by decide))
    · exact three_neighbors_card_ge (hmem_v 10) (hmem_v 12) (hmem_v 15)
        e10 e11 e12
        (hne 10 12 (by decide)) (hne 10 15 (by decide)) (hne 12 15 (by decide))
    · exact three_neighbors_card_ge (hmem_v 10) (hmem_v 13) (hmem_v 16)
        e20 e21 e22
        (hne 10 13 (by decide)) (hne 10 16 (by decide)) (hne 13 16 (by decide))
    · exact three_neighbors_card_ge (hmem_v 11) (hmem_v 12) (hmem_v 17)
        e30 e31 e32
        (hne 11 12 (by decide)) (hne 11 17 (by decide)) (hne 12 17 (by decide))
    · exact three_neighbors_card_ge (hmem_v 11) (hmem_v 13) (hmem_v 18)
        e40 e41 e42
        (hne 11 13 (by decide)) (hne 11 18 (by decide)) (hne 13 18 (by decide))
    · exact three_neighbors_card_ge (hmem_v 12) (hmem_v 13) (hmem_v 19)
        e50 e51 e52
        (hne 12 13 (by decide)) (hne 12 19 (by decide)) (hne 13 19 (by decide))
    · exact three_neighbors_card_ge (hmem_v 14) (hmem_v 15) (hmem_v 17)
        e60 e61 e62
        (hne 14 15 (by decide)) (hne 14 17 (by decide)) (hne 15 17 (by decide))
    · exact three_neighbors_card_ge (hmem_v 14) (hmem_v 16) (hmem_v 18)
        e70 e71 e72
        (hne 14 16 (by decide)) (hne 14 18 (by decide)) (hne 16 18 (by decide))
    · exact three_neighbors_card_ge (hmem_v 15) (hmem_v 16) (hmem_v 19)
        e80 e81 e82
        (hne 15 16 (by decide)) (hne 15 19 (by decide)) (hne 16 19 (by decide))
    · exact three_neighbors_card_ge (hmem_v 17) (hmem_v 18) (hmem_v 19)
        e90 e91 e92
        (hne 17 18 (by decide)) (hne 17 19 (by decide)) (hne 18 19 (by decide))
    · exact three_neighbors_card_ge (hmem_v 0) (hmem_v 1) (hmem_v 2)
        ((dist_comm _ _).trans e00) ((dist_comm _ _).trans e10) ((dist_comm _ _).trans e20)
        (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide))
    · exact three_neighbors_card_ge (hmem_v 0) (hmem_v 3) (hmem_v 4)
        ((dist_comm _ _).trans e01) ((dist_comm _ _).trans e30) ((dist_comm _ _).trans e40)
        (hne 0 3 (by decide)) (hne 0 4 (by decide)) (hne 3 4 (by decide))
    · exact three_neighbors_card_ge (hmem_v 1) (hmem_v 3) (hmem_v 5)
        ((dist_comm _ _).trans e11) ((dist_comm _ _).trans e31) ((dist_comm _ _).trans e50)
        (hne 1 3 (by decide)) (hne 1 5 (by decide)) (hne 3 5 (by decide))
    · exact three_neighbors_card_ge (hmem_v 2) (hmem_v 4) (hmem_v 5)
        ((dist_comm _ _).trans e21) ((dist_comm _ _).trans e41) ((dist_comm _ _).trans e51)
        (hne 2 4 (by decide)) (hne 2 5 (by decide)) (hne 4 5 (by decide))
    · exact three_neighbors_card_ge (hmem_v 0) (hmem_v 6) (hmem_v 7)
        ((dist_comm _ _).trans e02) ((dist_comm _ _).trans e60) ((dist_comm _ _).trans e70)
        (hne 0 6 (by decide)) (hne 0 7 (by decide)) (hne 6 7 (by decide))
    · exact three_neighbors_card_ge (hmem_v 1) (hmem_v 6) (hmem_v 8)
        ((dist_comm _ _).trans e12) ((dist_comm _ _).trans e61) ((dist_comm _ _).trans e80)
        (hne 1 6 (by decide)) (hne 1 8 (by decide)) (hne 6 8 (by decide))
    · exact three_neighbors_card_ge (hmem_v 2) (hmem_v 7) (hmem_v 8)
        ((dist_comm _ _).trans e22) ((dist_comm _ _).trans e71) ((dist_comm _ _).trans e81)
        (hne 2 7 (by decide)) (hne 2 8 (by decide)) (hne 7 8 (by decide))
    · exact three_neighbors_card_ge (hmem_v 3) (hmem_v 6) (hmem_v 9)
        ((dist_comm _ _).trans e32) ((dist_comm _ _).trans e62) ((dist_comm _ _).trans e90)
        (hne 3 6 (by decide)) (hne 3 9 (by decide)) (hne 6 9 (by decide))
    · exact three_neighbors_card_ge (hmem_v 4) (hmem_v 7) (hmem_v 9)
        ((dist_comm _ _).trans e42) ((dist_comm _ _).trans e72) ((dist_comm _ _).trans e91)
        (hne 4 7 (by decide)) (hne 4 9 (by decide)) (hne 7 9 (by decide))
    · exact three_neighbors_card_ge (hmem_v 5) (hmem_v 8) (hmem_v 9)
        ((dist_comm _ _).trans e52) ((dist_comm _ _).trans e82) ((dist_comm _ _).trans e92)
        (hne 5 8 (by decide)) (hne 5 9 (by decide)) (hne 8 9 (by decide))

end FishburnReedsProof
