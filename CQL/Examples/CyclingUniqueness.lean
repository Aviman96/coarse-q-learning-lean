module

public import CQL.Examples.Cycling
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniqueness in the centered three-menu example

Theorem E.1(i), including the family with `0 < h ≤ 2` in the uniqueness proof.
Appendix lines 2794–2798 and 2862–2892, physical PDF pp. 81–83.
-/

@[expose] public section

noncomputable section

namespace CQL.Cycling

/-- Log odds at probability `1/2+t`. Only arguments of absolute value below `1/2`
enter the estimates. -/
private def centeredLogOdds (t : ℝ) : ℝ :=
  Real.log (1 / 2 + t) - Real.log (1 / 2 - t)

private theorem centeredLogOdds_zero : centeredLogOdds 0 = 0 := by
  simp [centeredLogOdds]

private theorem centeredLogOdds_neg (t : ℝ) : centeredLogOdds (-t) = -centeredLogOdds t := by
  simp [centeredLogOdds, sub_eq_add_neg, add_comm]

private theorem centeredLogOdds_sigmoid (x : ℝ) :
    centeredLogOdds (Real.sigmoid x - 1 / 2) = x := by
  unfold centeredLogOdds
  rw [show 1 / 2 + (Real.sigmoid x - 1 / 2) = Real.sigmoid x by ring,
    show 1 / 2 - (Real.sigmoid x - 1 / 2) = 1 - Real.sigmoid x by ring,
    ← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg,
    Real.log_mul (Real.sigmoid_pos _).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

private theorem centeredLogOdds_strictMono :
    StrictMonoOn centeredLogOdds (Set.Ioo (-(1/2:ℝ)) (1/2)) := by
  intro u hu v hv huv
  exact sub_lt_sub (Real.log_lt_log (by linarith [hu.1]) (by linarith))
    (Real.log_lt_log (by linarith [hv.2]) (by linarith))

private theorem centeredLogOdds_pos {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 2) :
    0 < centeredLogOdds t := by
  rw [← centeredLogOdds_zero]
  exact centeredLogOdds_strictMono (by constructor <;> norm_num)
    ⟨by linarith, ht'⟩ ht

private theorem centeredLogOdds_deriv {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) (1/2)) :
    HasDerivAt centeredLogOdds (1 / (1 / 4 - t ^ 2)) t := by
  have hp : 0 < 1 / 2 + t := by linarith [ht.1]
  have hm : 0 < 1 / 2 - t := by linarith [ht.2]
  have h₁ := ((hasDerivAt_const t (1/2:ℝ)).add (hasDerivAt_id t)).log hp.ne'
  have h₂ := ((hasDerivAt_const t (1/2:ℝ)).sub (hasDerivAt_id t)).log hm.ne'
  apply (h₁.sub h₂).congr_deriv
  change (0 + 1) / (1 / 2 + t) - (0 - 1) / (1 / 2 - t) = 1 / (1 / 4 - t ^ 2)
  rw [zero_add, zero_sub, neg_div, sub_neg_eq_add, div_add_div _ _ hp.ne' hm.ne']
  congr 1 <;> ring

private theorem centeredLogOdds_convex :
    ConvexOn ℝ (Set.Ico (0:ℝ) (1/2)) centeredLogOdds := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ico _ _)
  · exact fun _ ht => (centeredLogOdds_deriv ht).continuousAt.continuousWithinAt
  · exact fun _ ht => (centeredLogOdds_deriv (interior_subset ht)).differentiableAt.differentiableWithinAt
  intro u hu v hv huv
  have hU := interior_subset hu
  have hV := interior_subset hv
  rw [(centeredLogOdds_deriv hU).deriv, (centeredLogOdds_deriv hV).deriv]
  apply one_div_le_one_div_of_le
  · nlinarith [mul_pos (sub_pos.mpr hV.2) (show 0 < 1 / 2 + v by linarith [hV.1])]
  · nlinarith [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ v + u by linarith [hU.1, hV.1])]

private theorem centeredLogOdds_secant {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v < 1/2) :
    centeredLogOdds u / u ≤ centeredLogOdds v / v := by
  have hz : (0 : ℝ) ∈ Set.Ico (0:ℝ) (1/2) := ⟨le_rfl, by norm_num⟩
  have h := centeredLogOdds_convex.monotoneOn_slope_gt hz
    (a := u) (b := v) ⟨⟨hu.le, huv.trans_lt hv⟩, hu⟩
    ⟨⟨hu.le.trans huv, hv⟩, hu.trans_le huv⟩ huv
  simpa only [slope_def_field, centeredLogOdds_zero, sub_zero] using h

/-- The factor left after eliminating sensitivity is strictly larger than two in
both orientations. Here `w = (1+r)/(2-q-r)`. -/
private theorem two_lt_height {d e w : ℝ}
    (hd : 0 < d) (hd' : d < 1 / 2) (he : 0 < e) (he' : e < 1 / 2)
    (hw : 2 / 3 < w) (hw' : e ≤ d → 1 < w) :
    2 < (1 + centeredLogOdds e / centeredLogOdds d) * ((d + e) / e) * w := by
  have hA := centeredLogOdds_pos hd hd'
  have hB := centeredLogOdds_pos he he'
  have first : 1 < 1 + centeredLogOdds e / centeredLogOdds d := by
    linarith [div_pos hB hA]
  have second : 0 < (d + e) / e := div_pos (add_pos hd he) he
  rcases le_total e d with hed | hde
  · have hs : 2 ≤ (d + e) / e := (le_div_iff₀ he).2 (by linarith)
    have hp : 2 < (1 + centeredLogOdds e / centeredLogOdds d) * ((d + e) / e) := by
      exact hs.trans_lt (lt_mul_of_one_lt_left second first)
    exact hp.trans (lt_mul_of_one_lt_right (lt_trans (by norm_num : (0:ℝ) < 2) hp) (hw' hed))
  · have hratio : e / d ≤ centeredLogOdds e / centeredLogOdds d :=
      (div_le_div_iff₀ hd hA).2 (by
        linarith [(div_le_div_iff₀ hd he).1 (centeredLogOdds_secant hd hde he')])
    have hfour : 4 ≤ (1 + e / d) * ((d + e) / e) := by
      field_simp [hd, he]
      nlinarith [sq_nonneg (d - e)]
    have hp := hfour.trans (mul_le_mul_of_nonneg_right (add_le_add_right hratio 1) second.le)
    have hwpos : 0 ≤ w := by linarith
    have := mul_le_mul_of_nonneg_right hp hwpos
    linarith

private theorem impossible_orientation {d e m n β h : ℝ}
    (hd : 0 < d) (hd' : d < 1/2) (he : 0 < e) (he' : e < 1/2)
    (hm : 0 < m) (hw : 2 / 3 < n / m) (hw' : e ≤ d → 1 < n / m)
    (h₁ : centeredLogOdds d * m = β * (d + e))
    (h₂ : (centeredLogOdds d + centeredLogOdds e) * n = β * h * e)
    (hh : h ≤ 2) : False := by
  have hA := centeredLogOdds_pos hd hd'
  have height : h = (1 + centeredLogOdds e / centeredLogOdds d) * ((d + e) / e) * (n / m) := by
    field_simp [hA.ne', he.ne', hm.ne']
    linear_combination h * e * h₁ - (d + e) * h₂
  exact (not_lt_of_ge hh) (height ▸ two_lt_height hd hd' he he' hw hw')

private theorem scaled_div_neg_iff {k t m : ℝ} (hk : 0 < k) (hm : 0 < m) :
    k * t / m < 0 ↔ t < 0 := by
  simp [div_neg_iff, mul_neg_iff, hm, hk, not_lt_of_ge hm.le, not_lt_of_ge hk.le]

private theorem centered_only {x y β h : ℝ}
    (hx : x ∈ Set.Ioo (-(1/2:ℝ)) (1/2)) (hy : y ∈ Set.Ioo (-(1/2:ℝ)) (1/2))
    (hβ : 0 < β) (hh : 0 < h) (hh' : h ≤ 2)
    (h₁ : centeredLogOdds x * (1 - x - y) = β * (x - y))
    (h₂ : (centeredLogOdds y - centeredLogOdds x) * (3/2 + y) = β * h * y) :
    x = 0 ∧ y = 0 := by
  have hm : 0 < 1 - x - y := by linarith [hx.2, hy.2]
  have hn : 0 < 3/2 + y := by linarith [hy.1]
  have hz : (0:ℝ) ∈ Set.Ioo (-(1/2:ℝ)) (1/2) := by constructor <;> norm_num
  have hxEq := (eq_div_iff hm.ne').2 h₁
  have hyEq := (eq_div_iff hn.ne').2 h₂
  rcases lt_trichotomy x 0 with hx0 | hx0 | hx0
  · have hneg := centeredLogOdds_strictMono hx hz hx0
    rw [centeredLogOdds_zero, hxEq, scaled_div_neg_iff hβ hm, sub_neg] at hneg
    have hpos := sub_pos.mpr (centeredLogOdds_strictMono hx hy hneg)
    rw [hyEq, div_pos_iff_of_pos_right hn, mul_pos_iff_of_pos_left (mul_pos hβ hh)] at hpos
    exfalso
    apply impossible_orientation (d := -x) (e := y) (m := 1 - x - y) (n := 3/2 + y)
      (β := β) (h := h) (by linarith) (by linarith [hx.1]) hpos hy.2 hm
    · apply (lt_div_iff₀ hm).2
      linarith [hx.1]
    · intro _
      apply (lt_div_iff₀ hm).2
      linarith [hx.1]
    · rw [centeredLogOdds_neg]
      linear_combination -h₁
    · rw [centeredLogOdds_neg]
      linear_combination h₂
    · exact hh'
  · subst x
    simp [centeredLogOdds_zero, hβ.ne'] at h₁
    exact ⟨rfl, h₁⟩
  · have hpos := centeredLogOdds_strictMono hz hx hx0
    rw [centeredLogOdds_zero, hxEq, div_pos_iff_of_pos_right hm,
      mul_pos_iff_of_pos_left hβ, sub_pos] at hpos
    have hneg := sub_neg.mpr (centeredLogOdds_strictMono hy hx hpos)
    rw [hyEq, scaled_div_neg_iff (mul_pos hβ hh) hn] at hneg
    exfalso
    apply impossible_orientation (d := x) (e := -y) (m := 1 - x - y) (n := 3/2 + y)
      (β := β) (h := h) hx0 hx.2 (by linarith) (by linarith [hy.1]) hm
    · apply (lt_div_iff₀ hm).2
      linarith [hy.1]
    · intro hed
      apply (lt_div_iff₀ hm).2
      linarith [hy.1]
    · linear_combination h₁
    · rw [centeredLogOdds_neg]
      linear_combination -h₂
    · exact hh'

/-- The equilibrium calibration in (E.8)–(E.9), written with centered log odds and
positive denominators cleared. -/
private theorem equilibrium_equations {h : ℝ} {β : Sensitivity} {v : Valuation Classes}
    (hv : IsSVE (tree h) β v) :
    let q := (shares β v).1
    let r := (shares β v).2
    centeredLogOdds (q - 1/2) * (2 - q - r) = (β : ℝ) * (q - r) ∧
      (centeredLogOdds (r - 1/2) - centeredLogOdds (q - 1/2)) * (1 + r) =
        (β : ℝ) * h * (r - 1/2) := by
  let q := (shares β v).1
  let r := (shares β v).2
  obtain ⟨hq, hr⟩ := shares_mem β v
  have hm : 0 < 2 - q - r := by dsimp [q, r]; linarith [hq.2, hr.2]
  have hn : 0 < 1 + r := by dsimp [r]; linarith [hr.1]
  have hval : v = recovered h q r :=
    (show v = assessment (tree h) β v from hv).trans (assessment_eq h β v)
  have ha : v 0 = 0 := congrFun hval 0
  have hb : v 1 = (r - q) / (2 - q - r) := congrFun hval 1
  have hc : v 2 = h * (r - 1/2) / (1 + r) := congrFun hval 2
  have hqL : centeredLogOdds (q - 1/2) = (β : ℝ) * (v 0 - v 1) :=
    centeredLogOdds_sigmoid _
  have hrL : centeredLogOdds (r - 1/2) = (β : ℝ) * (v 2 - v 1) :=
    centeredLogOdds_sigmoid _
  constructor
  · change centeredLogOdds (q - 1/2) * (2 - q - r) = _
    rw [hqL, ha, hb]
    change (β : ℝ) * (0 - (r - q) / (2 - q - r)) * (2 - q - r) = (β : ℝ) * (q - r)
    field_simp [hm.ne']
    ring
  · change (centeredLogOdds (r - 1/2) - centeredLogOdds (q - 1/2)) * (1 + r) = _
    rw [hrL, hqL, ha, ← mul_sub]
    rw [show v 2 - v 1 - (0 - v 1) = v 2 by ring, hc]
    change (β : ℝ) * (h * (r - 1/2) / (1 + r)) * (1 + r) = (β : ℝ) * h * (r - 1/2)
    field_simp [hn.ne']

/-- The entire centered family in Appendix E.3 has exactly one SVE for every finite
sensitivity, including zero and the upper payoff endpoint `h = 2`. -/
theorem isSVE_iff_zero {h : ℝ} (hh : 0 < h) (hh' : h ≤ 2)
    (β : Sensitivity) (v : Valuation Classes) : IsSVE (tree h) β v ↔ v = 0 := by
  refine ⟨fun hv => ?_, fun e => e ▸ isSVE_zero h β⟩
  let q := (shares β v).1
  let r := (shares β v).2
  have hval : v = recovered h q r :=
    (show v = assessment (tree h) β v from hv).trans (assessment_eq h β v)
  have hcenter : q = 1/2 ∧ r = 1/2 := by
    rcases (show 0 ≤ (β : ℝ) from β.coe_nonneg).eq_or_lt with hβ | hβ
    · norm_num [q, r, shares, ← hβ]
    obtain ⟨hq, hr⟩ := shares_mem β v
    obtain ⟨h₁, h₂⟩ := equilibrium_equations hv
    change centeredLogOdds (q - 1/2) * (2 - q - r) = (β : ℝ) * (q - r) at h₁
    change (centeredLogOdds (r - 1/2) - centeredLogOdds (q - 1/2)) * (1 + r) =
      (β : ℝ) * h * (r - 1/2) at h₂
    have hx : q - 1/2 ∈ Set.Ioo (-(1/2:ℝ)) (1/2) := by
      change 0 < q ∧ q < 1 at hq
      constructor <;> linarith [hq.1, hq.2]
    have hy : r - 1/2 ∈ Set.Ioo (-(1/2:ℝ)) (1/2) := by
      change 0 < r ∧ r < 1 at hr
      constructor <;> linarith [hr.1, hr.2]
    have ⟨h₃, h₄⟩ := centered_only hx hy hβ hh hh'
      (by convert h₁ using 2 <;> ring) (by convert h₂ using 2; ring)
    exact ⟨by linarith, by linarith⟩
  rw [hcenter.1, hcenter.2] at hval
  refine hval.trans ?_
  funext s
  fin_cases s <;> norm_num [recovered, bValue, cValue]

/-- Theorem E.1(i) specializes to the displayed (zero-A-payoff) table. -/
theorem base_equilibrium (β : Sensitivity) :
    (∀ v, IsSVE baseTree β v ↔ v = 0) ∧ propensity baseTree β 0 = ![1/6, 1/3, 1/2] :=
  ⟨isSVE_iff_zero (by norm_num) (by norm_num) β, propensity_zero _ β⟩

end CQL.Cycling
