module

public import CQL.Welfare.Sharpness
public import CQL.Prominence.ValuationLimit
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Appendix F.10, physical pp. 103–104. Clearing the positive scalar target
denominator gives a strictly increasing residual on the entire real line. -/

@[expose] public section
noncomputable section
open Filter Set CQL.Prominence
open scoped Topology
namespace CQL.ConflictingMenus
open Label

namespace Illustration

variable (β : Sensitivity)

def denominator (c : ℝ) : ℝ := 2*expValue β c + expValue β (3/5) + expValue β (2/5)

def target (c : ℝ) : ℝ := (expValue β c + expValue β (2/5)) / denominator β c

def residual (c : ℝ) : ℝ := (2*c-1)*expValue β c + c*expValue β (3/5) + (c-1)*expValue β (2/5)

theorem denominator_pos (c : ℝ) : 0 < denominator β c := by
  exact add_pos (add_pos (mul_pos (by norm_num) (expValue_pos β c)) (expValue_pos β _)) (expValue_pos β _)

theorem constant_targets (v : Valuation Label) :
    assessment illustration.tree β v A = 3/5 ∧ assessment illustration.tree β v B = 2/5 := by
  have h := (illustration.mem_payoffBox_iff _).mp (assessment_mem_payoffBox illustration.tree β v)
  exact ⟨h.1,h.2.1⟩

theorem assessment_C (c : ℝ) : assessment illustration.tree β (illustration.scores c) C = target β c := by
  let w := illustration.scores c
  have la : logit β w ac C = expValue β c / (expValue β (3/5) + expValue β c) := by
    rw [logit_of_mem _ _ (show C ∈ ac by decide), logitDenom, sum_ac]; rfl
  have lb : logit β w bc C = expValue β c / (expValue β (2/5) + expValue β c) := by
    rw [logit_of_mem _ _ (show C ∈ bc by decide), logitDenom, sum_bc]; rfl
  change rewardMass illustration.tree β w C / propensity illustration.tree β w C = _
  unfold rewardMass propensity
  rw [profileRewardMass_eq_sum_univ,selectionMass_eq_sum_univ,sum_menus,sum_menus]
  simp only [logitProfile,show menuAC.val = ac from rfl,show menuBC.val = bc from rfl,
    Family.payoff_ac_C,Family.payoff_bc_C,la,lb]
  change ((1/2:ℝ)*_ *1 + (1-1/2)*_*0) / ((1/2)*_ + (1-1/2)*_) = _
  unfold target denominator
  have ht := expValue_pos β c
  have ha := expValue_pos β (3/5)
  have hb := expValue_pos β (2/5)
  field_simp [ht.ne',(add_pos ha ht).ne',(add_pos hb ht).ne',show 2*expValue β c+expValue β (3/5)+expValue β (2/5) ≠ 0 by positivity]
  ring

theorem residual_eq (c : ℝ) : residual β c = (c - target β c)*denominator β c := by
  rw [target]; field_simp [(denominator_pos β c).ne']; unfold residual denominator; ring

theorem residual_zero_iff (c : ℝ) : residual β c = 0 ↔ c = target β c := by
  simp [residual_eq, (denominator_pos β c).ne',sub_eq_zero]

theorem hasDerivAt_residual (c : ℝ) : HasDerivAt (residual β)
    (2*expValue β c + (2*c-1)*((β : ℝ)*expValue β c) + expValue β (3/5) + expValue β (2/5)) c := by
  convert (((((hasDerivAt_id c).const_mul 2).sub_const 1).mul (hasDerivAt_expValue β c)).add
    ((hasDerivAt_id c).mul_const (expValue β (3/5)))).add
      (((hasDerivAt_id c).sub_const 1).mul_const (expValue β (2/5))) using 1
  · rfl
  · simp

theorem deriv_residual_pos (c : ℝ) : 0 < deriv (residual β) c := by
  rw [(hasDerivAt_residual β c).deriv]
  have tangent (x : ℝ) : (((β : ℝ)*(x-c))+1)*expValue β c ≤ expValue β x := by
    have H := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((β : ℝ)*(x-c))) (expValue_pos β c).le
    have e : Real.exp ((β : ℝ)*(x-c))*expValue β c = expValue β x := by
      unfold expValue; rw [← Real.exp_add]; congr 1; ring
    rwa [e] at H
  nlinarith only [tangent (3/5),tangent (2/5),expValue_pos β c]

theorem differentiableAt_target (c : ℝ) : DifferentiableAt ℝ (target β) c :=
  ((hasDerivAt_expValue β c).differentiableAt.add_const _).div
    ((((hasDerivAt_expValue β c).differentiableAt.const_mul 2).add_const _).add_const _) (denominator_pos β c).ne'

theorem deriv_target_lt_one {c : ℝ} (hc : c = target β c) : deriv (target β) c < 1 := by
  have hD := (((hasDerivAt_expValue β c).const_mul 2).add_const (expValue β (3/5))).add_const (expValue β (2/5))
  have hd := (((hasDerivAt_id c).sub (differentiableAt_target β c).hasDerivAt).mul hD).deriv
  have hpos := deriv_residual_pos β c
  rw [show residual β = fun x => (x-target β x)*denominator β x from funext (residual_eq β)] at hpos
  change deriv (fun x => (x-target β x)*denominator β x) c = _ at hd
  rw [hd] at hpos
  change 0 < (1-deriv (target β) c)*denominator β c + (c-target β c)*_ at hpos
  rw [← hc,sub_self,zero_mul,add_zero] at hpos
  exact sub_pos.mp (pos_of_mul_pos_left hpos (denominator_pos β c).le)

theorem existsUnique_root : ∃! c, c = target β c := by
  have zero : residual β 0 ≤ 0 := by
    simp only [residual,zero_mul,zero_sub]; linarith [expValue_pos β 0,expValue_pos β (2/5)]
  have one : 0 ≤ residual β 1 := by
    simp only [residual,mul_one,one_mul,sub_self,zero_mul,add_zero]; linarith [expValue_pos β 1,expValue_pos β (3/5)]
  have cont : Continuous (residual β) := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_residual β x).continuousAt
  obtain ⟨c,_,hc⟩ := intermediate_value_Icc zero_le_one cont.continuousOn ⟨zero,one⟩
  refine ⟨c,(residual_zero_iff β c).mp hc,fun v hv => ?_⟩
  exact (strictMono_of_deriv_pos (deriv_residual_pos β)).injective (((residual_zero_iff β v).mpr hv).trans hc.symm)

theorem root_bounds {c : ℝ} (hc : c = target β c) :
    (β = 0 → c = 1/2) ∧ (0 < β → 0 < c ∧ c < 1/2) := by
  constructor
  · rintro rfl; norm_num [target,denominator,expValue] at hc ⊢; exact hc
  · intro hp
    rw [hc]
    have hb : (0:ℝ) < β := hp
    have ord : expValue β (2/5) < expValue β (3/5) := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by norm_num) hb)
    refine ⟨div_pos (add_pos (expValue_pos β _) (expValue_pos β _)) (denominator_pos β c), ?_⟩
    rw [target,div_lt_iff₀ (denominator_pos β c)]; unfold denominator; linarith

theorem sve_iff {v : Valuation Label} : IsSVE illustration.tree β v ↔
    v = illustration.scores (v C) ∧ v C = target β (v C) := by
  constructor
  · intro hv
    have ab := constant_targets β v
    have eq : v = illustration.scores (v C) := by
      funext i; cases i with
      | A => exact (congrFun hv A).trans ab.1
      | B => exact (congrFun hv B).trans ab.2
      | C => rfl
    exact ⟨eq,(congrFun hv C).trans ((congrArg (fun w => assessment illustration.tree β w C) eq).trans (assessment_C β _))⟩
  · rintro ⟨eq,root⟩
    have ab := constant_targets β v
    funext i
    cases i with
    | A => exact (congrFun eq A).trans ab.1.symm
    | B => exact (congrFun eq B).trans ab.2.symm
    | C => exact root.trans ((assessment_C β (v C)).symm.trans
        (congrArg (fun w => assessment illustration.tree β w C) eq.symm))

/-- The equilibrium branch at every finite sensitivity, including the zero endpoint. -/
theorem equilibrium : ∃ c : ℝ, (∀ v, IsSVE illustration.tree β v ↔ v = illustration.scores c) ∧
    (β = 0 → c = 1/2) ∧ (0 < β → 0 < c ∧ c < 1/2) := by
  obtain ⟨c,hc,hu⟩ := existsUnique_root β
  refine ⟨c,fun v => ?_,root_bounds β hc⟩
  constructor
  · intro hv
    obtain ⟨eq,root⟩ := (sve_iff β).mp hv
    exact eq.trans (congrArg illustration.scores (hu _ root))
  · rintro rfl
    exact (sve_iff β).mpr ⟨rfl,hc⟩

end Illustration
end CQL.ConflictingMenus
