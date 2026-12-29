module

public import CQL.Wine.Spectrum
public import CQL.Wine.Interior
public import CQL.Dynamics.TwoClassGlobalStability
public import CQL.Equilibrium.Benchmark
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# High singleton payoffs

December 24, lines 741–749 and 3935–3941. Diminishing assessments
confine every finite share to [1/2,2/3). The global convergence and
local exponential conclusions refer to both actual dynamical systems.
-/

@[expose] public section
noncomputable section
namespace CQL.Wine
open Filter Set
open scoped Topology

theorem benchmark (z : ℝ) : Regularity.Benchmark (tree z) ![2,1] := by
  intro i ω _ hc
  rcases rows ω with rfl | rfl | rfl
  · exact congrFun (table z).2.2.1 i
  · simp [soloB] at hc
  · simp [soloC] at hc

theorem high_premia (i : Label) : 0 < Regularity.premium (tree (11/3)) ![2,1] i := by
  have hm : 0 < mass0 (tree (11/3)) {i} :=
    (mass0_pos_iff _ _).mpr (by change _ ∈ support.menus; revert i; decide)
  refine mul_pos hm (sub_pos.mpr ?_)
  obtain ⟨hb, hc⟩ := (table (11/3)).2.2.2
  fin_cases i <;> norm_num [hb, hc]

theorem high_exists (β : Sensitivity) : ∃ q, Root (11/3) β q := by
  obtain ⟨q, _, hq⟩ := root_between le_rfl zero_le_one le_rfl
    (Or.inl ⟨residual_zero (11/3) β, residual_one _ _⟩)
  exact ⟨q,hq⟩

def highShare (β : Sensitivity) : ℝ := (high_exists β).choose

def high (β : Sensitivity) := means (11/3) (highShare β)

theorem high_root (β : Sensitivity) : Root (11/3) β (highShare β) := (high_exists β).choose_spec

theorem high_share (β : Sensitivity) : share β (high β) = highShare β := (high_root β).share_eq

theorem high_sve (β : Sensitivity) : IsSVE (tree (11/3)) β (high β) := (high_root β).sve

theorem high_root_unique {β : Sensitivity} {q r : ℝ}
    (hq : Root (11/3) β q) (hr : Root (11/3) β r) : q = r := by
  have aux {x y : ℝ} (hx : Root (11/3) β x) (hy : Root (11/3) β y) : ¬ x < y := by
    intro h
    have hg := high_strictAnti (Ioo_subset_Icc_self hx.mem) (Ioo_subset_Icc_self hy.mem) h
    have hs := Real.sigmoid_le (mul_le_mul_of_nonneg_left hg.le β.coe_nonneg)
    exact h.not_ge (hy.symm.trans_le (hs.trans_eq hx))
  exact le_antisymm (le_of_not_gt (aux hr hq)) (le_of_not_gt (aux hq hr))

theorem high_iff (β : Sensitivity) (v : Valuation Label) :
    IsSVE (tree (11/3)) β v ↔ v = high β := by
  constructor
  · intro hv
    exact ((sve_iff _ _ _).mp hv).trans
      (congrArg (means (11/3)) (high_root_unique (root_of_sve hv) (high_root β)))
  · rintro rfl
    exact high_sve β

theorem high_bounds (β : Sensitivity) : highShare β ∈ Ico (1/2 : ℝ) (2/3) := by
  have h := high_root β
  have hq := Ioo_subset_Icc_self h.mem
  have hr : (2/3:ℝ) ∈ Icc 0 1 := by norm_num
  have he := (high_gap_zero hr).2 rfl
  have hu : highShare β < 2/3 := by
    by_contra! hle
    have hg := high_strictAnti.antitoneOn hr hq hle
    have hn := Real.sigmoid_le (mul_nonpos_of_nonneg_of_nonpos β.coe_nonneg (hg.trans_eq he))
    rw [Real.sigmoid_zero, show Real.sigmoid (β * gap (11/3) (highShare β)) = _ from h] at hn
    linarith
  have hg := high_strictAnti hq hr hu
  have hn := Real.sigmoid_le (mul_nonneg β.coe_nonneg (he.symm.trans_le hg.le))
  rw [Real.sigmoid_zero, show Real.sigmoid (β * gap (11/3) (highShare β)) = _ from h] at hn
  exact ⟨by linarith,hu⟩

theorem high_eigen (β : Sensitivity) :
    eigen (11/3) β (share β (high β)) ≤ -1 ∧
    (0 < β → eigen (11/3) β (share β (high β)) < -1) ∧
    (β = 0 → eigen (11/3) β (share β (high β)) = -1) := by
  have h := share_mem β (high β)
  have hn := high_slope_neg (Ioo_subset_Icc_self h)
  unfold eigen gain
  exact ⟨add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg β.coe_nonneg h.1.le) (sub_nonneg.mpr h.2.le)) hn.le),
    fun hb => add_lt_of_neg_right _ (mul_neg_of_pos_of_neg
      (mul_pos (mul_pos (show 0 < (β:ℝ) from hb) h.1) (sub_pos.mpr h.2)) hn),
    fun hb => by simp [hb]⟩

theorem high_dynamics (β : Sensitivity) :
    Stable (11/3) β (high β) ∧
    GloballyAsymptoticallyStable univ (IsNormalizedTrajectoryOn (tree (11/3)) β) (high β) ∧
    GloballyAsymptoticallyStable (jointStateDomain Label) (IsJointTrajectoryOn (tree (11/3)) β)
      (high β, propensity (tree (11/3)) β (high β)) :=
  ⟨stable_of_negative (high_sve β) ((high_eigen β).1.trans_lt (by norm_num)),
    twoClass_globalAsymptoticStability _ β _ (by decide) (high_sve β) fun v => (high_iff β v).mp⟩

theorem high_limits :
    Tendsto high atTop (𝓝 (fun _ => 3)) ∧
    Tendsto (fun β => logit β (high β) {0, 1} 0) atTop (𝓝 (2/3)) ∧
    Tendsto (fun β => logit β (high β) {0, 1} 1) atTop (𝓝 (1/3)) := by
  have hq : Tendsto highShare atTop (𝓝 (2/3)) := by
    refine interior_limit (Eventually.of_forall high_root) ?_ (fun _ h => (high_gap_zero h).mp)
    exact Eventually.of_forall fun β =>
      ⟨by linarith [(high_bounds β).1], by linarith [(high_bounds β).2]⟩
  have hv := (means_continuous (11/3) (q := 2/3) (by norm_num)).tendsto.comp hq
  rw [high_mixed_means] at hv
  have hc := hq.const_sub 1
  rw [show (1:ℝ) - 2/3 = 1/3 by norm_num] at hc
  refine ⟨hv, hq.congr fun β => ?_, hc.congr fun β => ?_⟩ <;> rw [logit_pair, high_share] <;> rfl

end CQL.Wine
