module

public import CQL.Examples.RobustPlane
public import CQL.Welfare.RobustBenchmarks
import CQL.Welfare.Accounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An unconditional upper bound on the three-menu limit set

December 24, (F.5) and lines 6296–6353. Any compact set of complete
joint orbits suffices. Periodicity, a unique equilibrium and the eventual
source calculation are unnecessary for this part. The ceiling applies
also at sensitivity zero.
-/

@[expose] public section

noncomputable section

open Set

namespace CQL.Cycling.Robust.Θ

variable (θ : Θ) {β : Sensitivity} {K : Set Joint} {p : Joint}

/-- The historical welfare on the plane, or instantaneous welfare when
evaluated instead at current logit probabilities. -/
def H (x : ℝ × ℝ) : ℝ := θ.avoid + θ.d * θ.X x.1 - θ.e * θ.Y x.2

theorem H_affine (x : ℝ × ℝ) :
    θ.H x = (θ.avoid + θ.a * θ.d - θ.b * θ.e) +
      (-(θ.a * θ.d)) * x.1 + θ.b * θ.e * x.2 := by
  unfold H X Y
  ring

theorem H_weighted (x : ℝ × ℝ) : θ.H x = ∑ s, θ.weighted x s := by
  rw [Fin.sum_univ_three]
  dsimp [weighted, H, X, Y, d, e, avoid]
  ring

theorem welfare_eq (h : HasCompactJointOrbits θ.tree β K) (hp : p ∈ K) :
    welfareStatistic p = θ.H (θ.project p) := by
  rw [welfareStatistic, θ.H_weighted]
  exact Finset.sum_congr rfl fun s _ => θ.weighted_project h hp s

theorem expected_eq (β : Sensitivity) (p : Joint) :
    expectedWelfare θ.tree β p = θ.H (shares β p.1) := by
  rw [expectedWelfare, welfare_eq_sum_profileRewardMass, θ.H_weighted,
    ← θ.rewardMass_eq β p.1]
  rfl

theorem C_le (hz : θ.t < θ.z) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : θ.C r ≤ θ.C 1 := by
  rw [C, C, mul_one, mul_one]
  rw [div_le_div_iff₀ (add_pos θ.c_pos (mul_pos θ.b_pos hr.1)) (add_pos θ.c_pos θ.b_pos)]
  linarith only [mul_pos (mul_pos θ.c_pos θ.b_pos) (mul_pos (sub_pos.mpr hz) (sub_pos.mpr hr.2))]

theorem B_lower (hg : θ.Good) {x : ℝ × ℝ} (hx : x ∈ Square) (hH : θ.avoid ≤ θ.H x) :
    (θ.e * θ.v + θ.d * θ.w) / (θ.e + θ.d) ≤ θ.B x.1 x.2 := by
  have hd : 0 < θ.d := sub_pos.mpr hg.1
  have he : 0 < θ.e := sub_pos.mpr hg.2.1
  have hy : 0 ≤ θ.d * θ.X x.1 - θ.e * θ.Y x.2 := by
    unfold H at hH
    linarith only [hH]
  rw [B, div_le_div_iff₀ (add_pos he hd) (add_pos (θ.X_pos hx.1.2) (θ.Y_pos hx.2.2))]
  linarith only [mul_nonneg (sub_nonneg.mpr hg.2.2.1.le) hy]

theorem C_lt_B (hg : θ.Good) {x : ℝ × ℝ} (hx : x ∈ Square) (hH : θ.avoid ≤ θ.H x) :
    θ.C x.2 < θ.B x.1 x.2 := by
  have hd : 0 < θ.d := sub_pos.mpr hg.1
  have he : 0 < θ.e := sub_pos.mpr hg.2.1
  refine lt_of_le_of_lt (θ.C_le hg.2.2.2.1 hx.2) (lt_of_lt_of_le ?_ (θ.B_lower hg hx hH))
  rw [C, mul_one, mul_one, div_lt_div_iff₀ (add_pos θ.c_pos θ.b_pos) (add_pos he hd)]
  exact hg.2.2.2.2.1

theorem current_B_majority (hg : θ.Good) (hb : 0 < β) {x : ℝ × ℝ}
    (hx : x ∈ Square) (hH : θ.avoid ≤ θ.H x) :
    1/2 < 1 - (shares β (θ.values x)).2 := by
  have hβ : 0 < (β : ℝ) := hb
  have h := Real.sigmoid_strictMono (mul_neg_of_pos_of_neg hβ
    (sub_neg.mpr (θ.C_lt_B hg hx hH)))
  rw [Real.sigmoid_zero] at h
  change 1/2 < 1 - Real.sigmoid (β * (θ.C x.2 - θ.B x.1 x.2))
  linarith

theorem drift_ceiling (hg : θ.Good) (h : HasCompactJointOrbits θ.tree β K)
    (hp : p ∈ K) (hw : θ.avoid ≤ welfareStatistic p) :
    expectedWelfare θ.tree β p - welfareStatistic p ≤ θ.a * θ.d - θ.b * θ.e / 2 := by
  have hd : 0 < θ.d := sub_pos.mpr hg.1
  have he : 0 < θ.e := sub_pos.mpr hg.2.1
  have hq : 0 < (shares β p.1).1 := (shares_mem β p.1).1.1
  have hr : (shares β p.1).2 ≤ 1/2 := by
    rw [θ.welfare_eq h hp] at hw
    have hc := θ.C_lt_B hg (θ.project_mem h hp) hw
    have hsig := Real.sigmoid_monotone
      (mul_nonpos_of_nonneg_of_nonpos β.property (sub_nonpos.mpr hc.le))
    rw [Real.sigmoid_zero] at hsig
    rw [← θ.values_project h hp, one_div]
    exact hsig
  rw [θ.expected_eq]
  unfold H X Y
  linarith only [hw, mul_pos (mul_pos θ.a_pos hd) hq,
    mul_nonneg (mul_pos θ.b_pos he).le (sub_nonneg.mpr hr)]

theorem max_lt_avoid (hg : θ.Good) (h : HasCompactJointOrbits θ.tree β K)
    (hp : p ∈ K) (hm : IsMaxOn welfareStatistic K p) :
    welfareStatistic p < θ.avoid := by
  have he := h.extremum (f := welfareStatistic) (g := expectedWelfare θ.tree β)
    (fun _ hγ => hγ.hasDerivAt_welfareStatistic 0) hp (.inr hm)
  by_contra! hle
  linarith only [he, θ.drift_ceiling hg h hp hle, hg.2.2.2.2.2]

theorem welfare_lt_avoid (hg : θ.Good) (h : HasCompactJointOrbits θ.tree β K)
    (hp : p ∈ K) : welfareStatistic p < θ.avoid := by
  obtain ⟨q,hq,hm⟩ := h.compact.exists_isMaxOn ⟨p,hp⟩ continuous_welfareStatistic.continuousOn
  exact lt_of_le_of_lt (hm hp) (θ.max_lt_avoid hg h hq hm)

end CQL.Cycling.Robust.Θ
