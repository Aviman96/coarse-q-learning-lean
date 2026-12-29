module

public import CQL.MenuScores.Calibration
public import CQL.Equilibrium.HighSensitivity

/-! # The value of menu information, without a strictness hypothesis -/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology
namespace CQL.MenuScores

variable {S : Type*} [Fintype S] [DecidableEq S]

omit [Fintype S] in
theorem maximum (v : Valuation S) {w : Finset S} {r : S} (hr : r ∈ w)
    (h : ∀ s ∈ w, v s ≤ v r) :
    Tendsto (fun β : Sensitivity => ∑ s ∈ w, logit β v w s * v s) atTop (𝓝 (v r)) := by
  have zero (s : S) (hs : s ∈ w) :
      Tendsto (fun β : Sensitivity => logit β v w s * (v s - v r)) atTop (𝓝 0) := by
    rcases (h s hs).eq_or_lt with he|hl
    · simp [he]
    have hb : Tendsto (fun β : Sensitivity => (β : ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mpr tendsto_id
    have hz : Tendsto (fun β : Sensitivity => logit β v w s) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (Real.tendsto_exp_atBot.comp (hb.atTop_mul_const_of_neg (sub_neg.mpr hl)))
        (fun β => logit_nonneg β v w s) (fun β => logit_le_exp_gap β v s hr)
    simpa only [zero_mul] using hz.mul_const (v s - v r)
  have ht : Tendsto (fun β : Sensitivity => ∑ s ∈ w, logit β v w s * (v s - v r))
      atTop (𝓝 (∑ _s ∈ w, (0:ℝ))) := tendsto_finsetSum _ zero
  have hh := ht.add_const (v r)
  simpa only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,sum_logit _ _ ⟨r,hr⟩,
    one_mul,sub_add_cancel,Finset.sum_const_zero,zero_add] using hh

theorem efficient (T : ReducedTree S) :
    Tendsto (informed T) atTop (𝓝 (menuWelfare T)) := by
  unfold informed menuWelfare
  apply tendsto_finsetSum
  intro w _
  obtain ⟨r,hr,hmax⟩ := Finset.exists_max_image w.val (payoff0 T w.val)
    (T.support.menu_ne _ w.property)
  have e : menuMax T.support (payoff0 T w.val) w = payoff0 T w.val r :=
    le_antisymm ((menuMax_le_iff _ _ _ _).mpr hmax) (le_menuMax _ _ _ hr)
  rw [e]
  exact (maximum _ hr hmax).const_mul _

end CQL.MenuScores
