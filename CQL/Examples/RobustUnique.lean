module

public import CQL.Examples.RobustUniqueLimits
public import CQL.Equilibrium.Existence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniform eventual uniqueness on the full three-menu parameter space

December 24, E.2, first clause of (i), lines 5428–5431 and 5437–5482.
After uniform localization, the exact finite differences of B and C give
injectivity on a fixed interior neighborhood. Existence uses the general
fixed-point theorem on the actual payoff box.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace CQL.Cycling.Robust

/-- Strict bounds used to compare two roots. They hold on a neighborhood
of the positive perturbation and its limiting shares. -/
private structure Regular (θ : Θ) (p : ℝ × ℝ) : Prop where
  q : p.1 ∈ Ioo (1/4) (3/4)
  r : p.2 ∈ Ioo (1/4) (3/4)
  Bq : 1/4 < θ.a * (θ.v - θ.B p.1 p.2)
  Br : |θ.b * (θ.B p.1 p.2 - θ.w)| < 1
  Cr : 1/4 < θ.b * (θ.z - θ.C p.2)

private theorem regular_nhds :
    {z : Θ × ℝ × ℝ | Regular z.1 z.2} ∈
      𝓝 (plus, (7378/14751 : ℝ), (76/149 : ℝ)) := by
  let z₀ : Θ × ℝ × ℝ := (plus, 7378/14751, 76/149)
  have h : Tendsto id (𝓝 z₀) (𝓝 z₀) := tendsto_id
  have hq := h.snd_nhds.fst_nhds
  have hr := h.snd_nhds.snd_nhds
  obtain ⟨ha, hb, _, _, hv, hw, hz, _⟩ := tendsto_plus_coordinates h.fst_nhds
  have hB := tendsto_B_plus h.fst_nhds hq hr (by norm_num [z₀])
  have hC := tendsto_C_plus h.fst_nhds hr (by norm_num [z₀])
  have hq' := hq.eventually (Ioo_mem_nhds
    (show (1:ℝ)/4 < z₀.2.1 by norm_num [z₀]) (show z₀.2.1 < 3/4 by norm_num [z₀]))
  have hr' := hr.eventually (Ioo_mem_nhds
    (show (1:ℝ)/4 < z₀.2.2 by norm_num [z₀]) (show z₀.2.2 < 3/4 by norm_num [z₀]))
  have hBq := (ha.mul (hv.sub hB)).eventually_const_lt (u := 1/4) (by norm_num [z₀])
  have hBr := (hb.mul (hB.sub hw)).abs.eventually_lt_const (u := 1) (by norm_num [z₀])
  have hCr := (hb.mul (hz.sub hC)).eventually_const_lt (u := 1/4) (by norm_num [z₀])
  filter_upwards [hq', hr', hBq, hBr, hCr] with z hq hr hBq hBr hCr
  exact ⟨hq, hr, hBq, hBr, hCr⟩

namespace Θ

variable (θ : Θ) {p p' : ℝ × ℝ}

private theorem B_balance (hp : p ∈ Square) :
    θ.B p.1 p.2 * (θ.X p.1 + θ.Y p.2) = θ.v * θ.X p.1 + θ.w * θ.Y p.2 :=
  div_mul_cancel₀ _ (add_pos (θ.X_pos hp.1.2) (θ.Y_pos hp.2.2)).ne'

private theorem C_balance (hp : p ∈ Square) :
    θ.C p.2 * (θ.c + θ.b * p.2) = θ.c * θ.t + θ.b * θ.z * p.2 :=
  div_mul_cancel₀ _ (add_pos θ.c_pos (mul_pos θ.b_pos hp.2.1)).ne'

/-- The B balance at two interior points, with the q difference isolated. -/
theorem B_difference (hp : p ∈ Square) (hp' : p' ∈ Square) :
    θ.a * (θ.v - θ.B p.1 p.2) * (p.1 - p'.1) =
      θ.b * (θ.B p.1 p.2 - θ.w) * (p.2 - p'.2) +
      (θ.B p'.1 p'.2 - θ.B p.1 p.2) * (θ.X p'.1 + θ.Y p'.2) := by
  have h := θ.B_balance hp
  have h' := θ.B_balance hp'
  unfold X Y at h h' ⊢
  linear_combination h - h'

/-- The C balance at two interior points, with the r difference isolated. -/
theorem C_difference (hp : p ∈ Square) (hp' : p' ∈ Square) :
    θ.b * (θ.z - θ.C p.2) * (p.2 - p'.2) =
      (θ.C p.2 - θ.C p'.2) * (θ.c + θ.b * p'.2) := by
  linear_combination θ.C_balance hp' - θ.C_balance hp

private theorem B_estimate (hp : p ∈ Square) (hp' : p' ∈ Square) (h : Regular θ p) :
    1/4 * |p.1 - p'.1| ≤ |p.2 - p'.2| + |θ.B p.1 p.2 - θ.B p'.1 p'.2| := by
  have hD : |θ.X p'.1 + θ.Y p'.2| ≤ 1 := by
    rw [abs_of_pos (add_pos (θ.X_pos hp'.1.2) (θ.Y_pos hp'.2.2))]
    unfold X Y
    linarith [θ.mass, θ.c_pos, mul_pos θ.a_pos hp'.1.1, mul_pos θ.b_pos hp'.2.1]
  calc
    _ ≤ |θ.a * (θ.v - θ.B p.1 p.2)| * |p.1 - p'.1| :=
      mul_le_mul_of_nonneg_right (h.Bq.le.trans (le_abs_self _)) (abs_nonneg _)
    _ = |θ.b * (θ.B p.1 p.2 - θ.w) * (p.2 - p'.2) +
        (θ.B p'.1 p'.2 - θ.B p.1 p.2) * (θ.X p'.1 + θ.Y p'.2)| := by
      rw [← abs_mul, θ.B_difference hp hp']
    _ ≤ _ := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) h.Br.le
      · rw [abs_mul, abs_sub_comm (θ.B p'.1 p'.2)]
        exact mul_le_of_le_one_right (abs_nonneg _) hD

private theorem C_estimate (hp : p ∈ Square) (hp' : p' ∈ Square) (h : Regular θ p) :
    1/4 * |p.2 - p'.2| ≤ |θ.C p.2 - θ.C p'.2| := by
  have hD : |θ.c + θ.b * p'.2| ≤ 1 := by
    rw [abs_of_pos (add_pos θ.c_pos (mul_pos θ.b_pos hp'.2.1))]
    linarith [θ.mass, θ.a_pos, mul_lt_mul_of_pos_left hp'.2.2 θ.b_pos]
  calc
    _ ≤ |θ.b * (θ.z - θ.C p.2)| * |p.2 - p'.2| :=
      mul_le_mul_of_nonneg_right (h.Cr.le.trans (le_abs_self _)) (abs_nonneg _)
    _ ≤ _ := by
      rw [← abs_mul, θ.C_difference hp hp', abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hD

/-- The extra threshold for injectivity is independent of the threshold
that places every equilibrium in the fixed neighborhood. -/
private theorem gap_estimate {β : Sensitivity} {x y q q' : ℝ} (hβ : (1024 : ℝ) ≤ β)
    (hx : Real.sigmoid (β * x) = q) (hy : Real.sigmoid (β * y) = q')
    (hq : q ∈ Ioo (1/4) (3/4)) (hq' : q' ∈ Ioo (1/4) (3/4)) :
    64 * |x-y| ≤ |q-q'| := by
  rw [← hx] at hq
  rw [← hy] at hq'
  have h := sigmoid_gap_bound hq hq'
  rw [hx, hy, ← mul_sub, abs_mul, abs_of_nonneg (NNReal.coe_nonneg β)] at h
  linarith only [h, mul_le_mul_of_nonneg_right hβ (abs_nonneg (x-y))]

/-- The two balance estimates and the logit bounds imply
15 |Δq| ≤ 64 |Δr| and 15 |Δr| ≤ |Δq|, forcing both differences to vanish. -/
private theorem local_uniqueness {β : Sensitivity} (hβ : (1024 : ℝ) ≤ β)
    (he : θ.field β p = 0) (he' : θ.field β p' = 0)
    (h : Regular θ p) (h' : Regular θ p') : p = p' := by
  have hp := θ.mem_of_field_zero he
  have hp' := θ.mem_of_field_zero he'
  have hB := θ.B_estimate hp hp' h
  have hC := θ.C_estimate hp hp' h
  obtain ⟨hq, hr⟩ := θ.share_eq he
  obtain ⟨hq', hr'⟩ := θ.share_eq he'
  have h₁ := gap_estimate hβ hq hq' h.q h'.q
  have h₂ := gap_estimate hβ hr hr' h.r h'.r
  rw [show (θ.u - θ.B p.1 p.2) - (θ.u - θ.B p'.1 p'.2) =
    θ.B p'.1 p'.2 - θ.B p.1 p.2 by ring, abs_sub_comm (θ.B p'.1 p'.2)] at h₁
  rw [show (θ.C p.2 - θ.B p.1 p.2) - (θ.C p'.2 - θ.B p'.1 p'.2) =
    (θ.C p.2 - θ.C p'.2) - (θ.B p.1 p.2 - θ.B p'.1 p'.2) by ring] at h₂
  have h₃ := abs_sub_le (θ.C p.2 - θ.C p'.2) (θ.B p.1 p.2 - θ.B p'.1 p'.2) 0
  rw [sub_zero, sub_zero] at h₃
  have hx : |p.1 - p'.1| = 0 := by
    linarith only [hB, hC, h₁, h₂, h₃, abs_nonneg (p.1 - p'.1)]
  have hy : |p.2 - p'.2| = 0 := by
    linarith only [hB, hC, h₁, h₂, h₃, abs_nonneg (p.2 - p'.2)]
  exact Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp hx)) (sub_eq_zero.mp (abs_eq_zero.mp hy))

end Θ

/-- December E.2, uniform uniqueness in part (i). The parameter neighborhood
allows all five incidence payoffs and all three admissible masses to vary. -/
theorem uniform_uniqueness :
    ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧
      ∃ b : Sensitivity, 0 < b ∧ ∀ θ ∈ U, ∀ β ≥ b, ∃! V, IsSVE θ.tree β V := by
  obtain ⟨U, hopen, hplus, b, hb, hloc⟩ := uniform_localization regular_nhds
  refine ⟨U, hopen, hplus, max b 1024, hb.trans_le (le_max_left _ _), ?_⟩
  intro θ hθ β hβ
  obtain ⟨V, _, hV⟩ := exists_isSVE_mem_payoffBox θ.tree β
  refine ⟨V, hV, ?_⟩
  intro V' hV'
  have h₀ : (1024 : ℝ) ≤ β := by
    have h := NNReal.coe_le_coe.mpr ((le_max_right b 1024).trans hβ)
    norm_num at h
    exact h
  have h₁ := θ.zero_of_sve hV'
  have h₂ := θ.zero_of_sve hV
  have h := hloc θ hθ β ((le_max_left b 1024).trans hβ)
  have heq := θ.local_uniqueness h₀ h₁ h₂ (h _ h₁) (h _ h₂)
  exact ((θ.sve_iff β V').mp hV').trans
    ((congrArg θ.values heq).trans ((θ.sve_iff β V).mp hV).symm)

end CQL.Cycling.Robust
