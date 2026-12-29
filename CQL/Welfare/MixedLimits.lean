module

public import CQL.Welfare.MixedIllustration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Selection in the mixed branch of December Lemma F.12

Lines 6815–6817, 6865–6886. Valuations alone do not identify
the choice probabilities on the second menu at a tie. Use the
full finite consistency equation before passing to the limit.
-/

@[expose] public section
noncomputable section

open Filter Set CQL.Prominence
open scoped Topology
namespace CQL.ConflictingMenus.Mixed
open Label

theorem target_below_limit {x : ℝ} (hx : x < 2/3) :
    Tendsto (fun β => target β x) atTop (𝓝 1) := by
  have ht := expValue_tendsto_zero (sub_neg.mpr hx)
  have ha := expValue_tendsto_zero (x := 3/5 - 2/3) (by norm_num)
  have h := (ht.add_const 1).div (((ht.const_mul 2).add ha).add_const 1) (by norm_num)
  rw [show (0:ℝ) + 1 = 1 by norm_num, show (2:ℝ) * 0 + 0 + 1 = 1 by norm_num, div_one] at h
  refine h.congr fun β => ?_
  simp only [Pi.div_apply, expValue_sub, target, denominator]
  have hV := expValue_pos β (2/3)
  field_simp [hV.ne']

theorem root_tendsto {c : Sensitivity → ℝ} (hc : ∀ β, c β = target β (c β)) :
    Tendsto c atTop (𝓝 (2/3)) := by
  refine tendsto_order.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · filter_upwards [(target_below_limit hx).eventually (lt_mem_nhds (hx.trans (by norm_num : (2:ℝ)/3 < 1)))] with β hb
    by_contra! h
    exact hb.not_ge ((decreasing β h).trans ((hc β).symm.le.trans h))
  · exact Eventually.of_forall fun β => lt_of_le_of_lt (by
      by_contra! h
      exact h.not_ge ((hc β).trans_le ((decreasing β h.le).trans (at_two_thirds β).le))) hx

theorem first_tendsto {c : Sensitivity → ℝ} (hc : ∀ β, c β = target β (c β)) :
    Tendsto (fun β => logit β (scores (c β)) ac C) atTop (𝓝 1) := by
  have h := expValue_tendsto_zero_of_tendsto
    ((root_tendsto hc).const_sub (3/5)) (by norm_num)
  have hc' := (tendsto_const_nhds (x := (1 : ℝ))).div (h.add_const 1) (by norm_num)
  norm_num at hc'
  refine hc'.congr fun β => ?_
  rw [logit_of_mem _ _ (show C ∈ ac by decide), logitDenom, sum_ac]
  change 1 / (expValue β (3/5 - c β) + 1) =
    expValue β (c β) / (expValue β (3/5) + expValue β (c β))
  rw [expValue_sub]
  field_simp [(expValue_pos β (c β)).ne']

theorem second_eq (β : Sensitivity) {c : ℝ} (hc : c = target β c) :
    logit β (scores c) bc C = logit β (scores c) ac C * (1-c) / c := by
  have pos := (target_pos β c).trans_eq hc.symm
  let u := logit β (scores c) ac C
  let q := logit β (scores c) bc C
  have he : c = rewardMass tree β (scores c) C / propensity tree β (scores c) C :=
    hc.trans (assessment_C β c).symm
  have h := (eq_div_iff (propensity_pos tree β (scores c) C).ne').mp he
  unfold rewardMass propensity at h
  rw [profileRewardMass_eq_sum_univ, selectionMass_eq_sum_univ, sum_menus, sum_menus] at h
  simp only [logitProfile, show menuAC.val = ac from rfl, show menuBC.val = bc from rfl,
    payoff_ac_C, payoff_bc_C] at h
  change c * (1/2 * u + (1 - 1/2) * q) = 1/2 * u * 1 + (1 - 1/2) * q * 0 at h
  change q = u * (1-c) / c
  rw [eq_div_iff pos.ne']
  linarith only [h]

theorem second_tendsto {c : Sensitivity → ℝ} (hc : ∀ β, c β = target β (c β)) :
    Tendsto (fun β => logit β (scores (c β)) bc C) atTop (𝓝 (1/2)) := by
  have h := root_tendsto hc
  have hu := first_tendsto hc
  have ht := (hu.mul (h.const_sub 1)).div h (by norm_num)
  rw [show (1:ℝ) * (1 - 2/3) / (2/3) = 1/2 by norm_num] at ht
  exact ht.congr fun β => (second_eq β (hc β)).symm

/-- The linear expression holds for every choice profile, independently
of consistency, greediness or a common ranking representation. -/
theorem welfare_eq (q : ChoiceProfile support) :
    welfare tree q = 19/30 + 1/5 * q.val menuAC C - 1/3 * q.val menuBC C := by
  have ha := q.sum_row menuAC
  have hb := q.sum_row menuBC
  rw [show menuAC.val = ac from rfl, sum_ac] at ha
  rw [show menuBC.val = bc from rfl, sum_bc] at hb
  unfold welfare
  rw [sum_menus]
  change tree.parameters.mass menuAC * (∑ s ∈ ac, _) +
    tree.parameters.mass menuBC * (∑ s ∈ bc, _) = _
  rw [mass, mass, sum_ac, sum_bc]
  simp only [show menuAC.val = ac from rfl, show menuBC.val = bc from rfl,
    payoff_ac_A, payoff_bc_B, payoff_ac_C, payoff_bc_C]
  linarith only [ha, hb]

theorem welfare_le (q : ChoiceProfile support) : welfare tree q ≤ 5/6 := by
  rw [welfare_eq]
  linarith only [q.le_one menuAC C, q.nonneg menuBC C]

theorem welfare_oracleSelector : welfare tree (pureProfile oracleSelector) = 5/6 := by
  rw [welfare_eq]
  norm_num [oracleSelector]

theorem coarseWelfare_eq : coarseWelfare tree = 5/6 := by
  have hg := isGreatest_coarseWelfare tree
  apply le_antisymm
  · obtain ⟨q, _, hq⟩ := hg.1
    rw [← hq]
    exact welfare_le q
  · rw [← welfare_oracleSelector]
    exact hg.2 (mem_image_of_mem _ oracle_strict.pureProfile_mem_commonScoreClosure)

theorem welfare_tendsto {c : Sensitivity → ℝ} (hc : ∀ β, c β = target β (c β)) :
    Tendsto (fun β => welfare tree (logitProfile support β (scores (c β)))) atTop (𝓝 (2/3)) := by
  have h := (((first_tendsto hc).const_mul (1/5)).const_add (19/30)).sub
    ((second_tendsto hc).const_mul (1/3))
  rw [show (19:ℝ)/30 + 1/5 * 1 - 1/3 * (1/2) = 2/3 by norm_num] at h
  exact h.congr fun β => (welfare_eq _).symm

/-- All four limits concern the same equilibrium selection, along
the full real filter of finite nonnegative sensitivities. -/
theorem selected_limits {v : Sensitivity → Valuation Label} (hv : ∀ β, IsSVE tree β (v β)) :
    Tendsto (fun β => v β C) atTop (𝓝 (2/3)) ∧
    Tendsto (fun β => logit β (v β) ac C) atTop (𝓝 1) ∧
    Tendsto (fun β => logit β (v β) bc C) atTop (𝓝 (1/2)) ∧
    Tendsto (fun β => welfare tree (logitProfile support β (v β))) atTop (𝓝 (2/3)) ∧
    coarseWelfare tree = 5/6 := by
  have he (β) := (sve_iff β).mp (hv β)
  have hc := fun β => (he β).2
  exact ⟨root_tendsto hc,
    (first_tendsto hc).congr fun β => congrArg (fun w => logit β w ac C) (he β).1.symm,
    (second_tendsto hc).congr fun β => congrArg (fun w => logit β w bc C) (he β).1.symm,
    (welfare_tendsto hc).congr fun β =>
      congrArg (fun w => welfare tree (logitProfile support β w)) (he β).1.symm,
    coarseWelfare_eq⟩

end CQL.ConflictingMenus.Mixed
