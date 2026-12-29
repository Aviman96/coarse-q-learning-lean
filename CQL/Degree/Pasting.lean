module

public import CQL.Degree.Tally
public import CQL.Math.CoordinateCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Comparing regular oriented counts by pasting in a zero-free collar
-/

@[expose] public section
noncomputable section
namespace CQL.Degree
open CQL.Orientation Set Filter Metric
open scoped ContDiff Topology
variable {ι : Type*} [Fintype ι]

def window (p : Space ι) (r : ℝ) (x : Space ι) :=
  cutoff 2 ((4 / r) • (x - p))

theorem window_smooth (p : Space ι) (r : ℝ) : ContDiff ℝ ∞ (window p r) :=
  by
    have hc : ContDiff ℝ ∞ (fun x : Space ι => (4 / r) • (x - p)) := by fun_prop
    exact (cutoff_smooth 2).comp hc

variable {r : ℝ} {p x : Space ι}

theorem window_norm (p : Space ι) (r : ℝ) (x : Space ι) : ‖window p r x‖ ≤ 1 := by
  have he := cutoff_mem 2 ((4 / r) • (x - p))
  exact (Real.norm_of_nonneg he.1).trans_le he.2

theorem window_one (hr : 0 < r) (hx : dist x p < r/2) : window p r x = 1 := by
  apply cutoff_one (by norm_num)
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 4 / r),← dist_eq_norm,div_mul_eq_mul_div]
  exact (div_le_iff₀ hr).mpr (by linarith)

theorem window_zero (hr : 0 < r) (hx : r ≤ dist x p) : window p r x = 0 := by
  apply cutoff_zero (by norm_num)
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 4 / r),← dist_eq_norm,div_mul_eq_mul_div]
  exact (lt_div_iff₀ hr).mpr (by linarith)

def blend (F G : Space ι → Space ι) (p : Space ι) (r : ℝ) (x : Space ι) : Space ι :=
  G x + window p r x • (F x - G x)

variable {F G : Space ι → Space ι}

theorem blend_inner (F G : Space ι → Space ι) (hr : 0 < r)
    (hx : dist x p < r/2) : blend F G p r =ᶠ[𝓝 x] F := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hx)] with y hy
  rw [blend,window_one hr (mem_ball.mp hy),one_smul,add_comm,sub_add_cancel]

theorem blend_outer (F G : Space ι → Space ι) (hr : 0 < r)
    (hx : r < dist x p) : blend F G p r =ᶠ[𝓝 x] G := by
  have he : ∀ᶠ y in 𝓝 x, r < dist y p :=
    (continuous_id.dist (continuous_const (y := p))).continuousAt (lt_mem_nhds hx)
  filter_upwards [he] with y hy
  rw [blend,window_zero hr (le_of_lt hy),zero_smul,add_zero]

theorem blend_ne (p : Space ι) (r : ℝ) (h : ‖F x - G x‖ < ‖G x‖) : blend F G p r x ≠ 0 := by
  intro he
  have ht := norm_smul_le (window p r x) (F x - G x)
  rw [show window p r x • (F x - G x) = -G x by
    exact eq_neg_of_add_eq_zero_right he,norm_neg] at ht
  exact h.not_ge (ht.trans (mul_le_of_le_one_left (norm_nonneg _) (window_norm p r x)))

theorem blend_bound (hF : Good F) (hG : Good G) (p : Space ι) (r : ℝ) :
    ∃ B, ∀ x, ‖x - blend F G p r x‖ ≤ B := by
  obtain ⟨A,hA⟩ := hF.bound
  obtain ⟨B,hB⟩ := hG.bound
  refine ⟨B + (B+A),fun x => ?_⟩
  have hd : ‖F x - G x‖ ≤ B + A := by
    rw [show F x - G x = x - G x - (x - F x) by abel]
    exact (norm_sub_le _ _).trans (add_le_add (hB x) (hA x))
  rw [blend,← sub_sub]
  exact (norm_sub_le _ _).trans (add_le_add (hB _) ((norm_smul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (window_norm p r x)).trans hd)))

theorem blend_good (hF : Good F) (hG : Good G) (hr : 0 < r)
    (hs : ∀ x, r/2 ≤ dist x p → dist x p ≤ r → ‖F x - G x‖ < ‖G x‖) :
    Good (blend F G p r) := by
  refine ⟨hG.smooth.add ((window_smooth p r).smul (hF.smooth.sub hG.smooth)),
    blend_bound hF hG p r,fun x hx => ?_⟩
  rcases lt_or_ge (dist x p) (r/2) with hi | hi
  · have he := blend_inner F G hr hi
    rw [jac,he.fderiv_eq (𝕜 := ℝ)]
    exact hF.regular x (he.eq_of_nhds.symm.trans hx)
  rcases lt_or_ge r (dist x p) with ho | ho
  · have he := blend_outer F G hr ho
    rw [jac,he.fderiv_eq (𝕜 := ℝ)]
    exact hG.regular x (he.eq_of_nhds.symm.trans hx)
  exact (blend_ne p r (hs x hi ho) hx).elim

theorem paste_eq (hF : Good F) (hG : Good G) (hr : 0 < r)
    (hf : ∀ x, r/2 ≤ dist x p → dist x p ≤ r → F x ≠ 0)
    (hs : ∀ x, r/2 ≤ dist x p → dist x p ≤ r → ‖F x - G x‖ < ‖G x‖) :
    tally F (ball p r) = tally G (ball p r) := by
  let H := blend F G p r
  have hH : Good H := blend_good hF hG hr hs
  have hi : tally H (ball p r) = tally F (ball p r) := by
    refine tally_eq fun x hx he => blend_inner F G hr ?_
    by_contra! h
    exact he.elim (fun h₀ => blend_ne p r (hs x h (mem_ball.mp hx).le) h₀)
      (hf x h (mem_ball.mp hx).le)
  have ho : tally H (ball p r)ᶜ = tally G (ball p r)ᶜ := by
    refine tally_eq fun x hx he => blend_outer F G hr ?_
    have hl := le_of_not_gt (mt mem_ball.mpr hx)
    by_contra! h
    have hu := hs x ((half_lt_self hr).le.trans hl) h
    rcases he with he | he
    · exact blend_ne p r hu he
    · exact (norm_nonneg _).not_gt (hu.trans_eq (norm_eq_zero.mpr he))
  have hm := hH.partition (ball p r)
  rw [hi,ho,← hG.partition (ball p r)] at hm
  exact add_right_cancel hm

end CQL.Degree
