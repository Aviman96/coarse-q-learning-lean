module

public import CQL.Welfare.IllustrationStability
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The second branch of December Lemma F.12

Lines 6803–6862. The historical two-menu family has b < a. For the
mixed limit b = 2/3 > 3/5 we keep its support and menu probabilities,
and supply the actual new payoff incidence. The scalar target decreases,
so no convexity or small-sensitivity restriction is needed.
-/

@[expose] public section
noncomputable section

open Filter Set CQL.Prominence
open scoped Topology
namespace CQL.ConflictingMenus.Mixed
open Label

def scores (c : ℝ) : Valuation Label
  | A => 3/5
  | B => 2/3
  | C => c

def row (ω : Finset Label) : Valuation Label := scores (if ω = ac then 1 else 0)

abbrev tree : ReducedTree Label where
  support := support
  parameters := { illustration.tree.parameters with payoff := restrictIncidences support row }

theorem mass (ω : Menu support) : tree.parameters.mass ω = 1/2 := by
  change illustration.tree.parameters.mass ω = _
  rcases menu_cases ω with rfl | rfl
  · rw [Family.mass_ac]; rfl
  · rw [Family.mass_bc]; norm_num [illustration]

theorem payoff_at (ω : Menu support) {s : Label} (hs : s ∈ ω.val) :
    payoff0 tree ω.val s = row ω.val s :=
  payoff0_of_mem tree ω.property hs

@[simp] theorem payoff_ac_A : payoff0 tree ac A = 3/5 :=
  payoff_at menuAC (show A ∈ ac by decide)
@[simp] theorem payoff_ac_C : payoff0 tree ac C = 1 :=
  (payoff_at menuAC (show C ∈ ac by decide)).trans (by simp [row, scores, menuAC])
@[simp] theorem payoff_bc_B : payoff0 tree bc B = 2/3 :=
  payoff_at menuBC (show B ∈ bc by decide)
@[simp] theorem payoff_bc_C : payoff0 tree bc C = 0 :=
  (payoff_at menuBC (show C ∈ bc by decide)).trans (by simp [row, scores, menuBC, ac_ne_bc.symm])

variable (β : Sensitivity)

def denominator (c : ℝ) : ℝ := 2 * expValue β c + expValue β (3/5) + expValue β (2/3)
def target (c : ℝ) : ℝ := (expValue β c + expValue β (2/3)) / denominator β c

theorem denominator_pos (c : ℝ) : 0 < denominator β c :=
  add_pos (add_pos (mul_pos (by norm_num) (expValue_pos β c)) (expValue_pos β _)) (expValue_pos β _)

theorem constant_targets (v : Valuation Label) :
    assessment tree β v A = 3/5 ∧ assessment tree β v B = 2/3 := by
  have const (s : Label) (a : ℝ) (hs : ∀ ω, row ω s = a) : assessment tree β v s = a := by
    rw [assessment_eq_weightedSum]
    calc
      _ = ∑ ω ∈ menusFor tree.support s, conditionalWeight tree β v s ω * a :=
        Finset.sum_congr rfl fun ω hω => by rw [payoff_at ω (mem_menusFor.mp hω), hs]
      _ = a := by rw [← Finset.sum_mul, sum_conditionalWeight, one_mul]
  exact ⟨const A _ (fun _ => rfl), const B _ (fun _ => rfl)⟩

theorem assessment_C (c : ℝ) : assessment tree β (scores c) C = target β c := by
  let w := scores c
  have la : logit β w ac C = expValue β c / (expValue β (3/5) + expValue β c) := by
    rw [logit_of_mem _ _ (show C ∈ ac by decide), logitDenom, sum_ac]; rfl
  have lb : logit β w bc C = expValue β c / (expValue β (2/3) + expValue β c) := by
    rw [logit_of_mem _ _ (show C ∈ bc by decide), logitDenom, sum_bc]; rfl
  change rewardMass tree β w C / propensity tree β w C = _
  unfold rewardMass propensity
  rw [profileRewardMass_eq_sum_univ, selectionMass_eq_sum_univ, sum_menus, sum_menus]
  simp only [logitProfile, show menuAC.val = ac from rfl, show menuBC.val = bc from rfl,
    payoff_ac_C, payoff_bc_C, la, lb]
  change ((1/2 : ℝ) * _ * 1 + (1 - 1/2) * _ * 0) / ((1/2) * _ + (1 - 1/2) * _) = _
  have ht := expValue_pos β c
  have ha := expValue_pos β (3/5)
  have hb := expValue_pos β (2/3)
  unfold target denominator
  field_simp [ht.ne', (add_pos ha ht).ne', (add_pos hb ht).ne',
    show 2 * expValue β c + expValue β (3/5) + expValue β (2/3) ≠ 0 from (denominator_pos β c).ne']
  ring

theorem derivative (c : ℝ) :
    HasDerivAt (target β)
      ((β : ℝ) * expValue β c * (expValue β (3/5) - expValue β (2/3)) / (denominator β c)^2) c := by
  have hD := (((hasDerivAt_expValue β c).const_mul 2).add_const (expValue β (3/5))).add_const
    (expValue β (2/3))
  have hN := (hasDerivAt_expValue β c).add_const (expValue β (2/3))
  convert hN.div hD (denominator_pos β c).ne' using 1
  · rfl
  unfold denominator
  ring

theorem slope (c : ℝ) : deriv (target β) c ≤ 0 := by
  rw [(derivative β c).deriv]
  have e : expValue β (3/5) ≤ expValue β (2/3) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by norm_num) β.property)
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg β.property (expValue_pos β c).le)
      (sub_nonpos.mpr e)) (sq_nonneg _)

theorem decreasing : Antitone (target β) :=
  antitone_of_deriv_nonpos (fun c => (derivative β c).differentiableAt) (slope β)

theorem target_pos (c : ℝ) : 0 < target β c :=
  div_pos (add_pos (expValue_pos _ _) (expValue_pos _ _)) (denominator_pos β c)

theorem at_two_thirds : target β (2/3) < 2/3 := by
  rw [target, div_lt_iff₀ (denominator_pos β _)]
  unfold denominator
  linarith only [expValue_pos β (3/5)]

theorem existsUnique_root : ∃! c, c = target β c := by
  have cont : Continuous (target β) := continuous_iff_continuousAt.mpr fun x =>
    (derivative β x).continuousAt
  have h₀ : (fun x => x - target β x) 0 ≤ 0 := sub_nonpos.mpr (target_pos β 0).le
  have h₁ : 0 ≤ (fun x => x - target β x) (2/3) := sub_nonneg.mpr (at_two_thirds β).le
  obtain ⟨c, _, hc⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2/3)
    (continuous_id.sub cont).continuousOn ⟨h₀, h₁⟩
  have h : c = target β c := sub_eq_zero.mp hc
  refine ⟨c, h, fun y hy => ?_⟩
  rcases le_total c y with hcy | hyc
  · exact le_antisymm (hy.trans_le ((decreasing β hcy).trans_eq h.symm)) hcy
  · exact le_antisymm hyc (h.trans_le ((decreasing β hyc).trans_eq hy.symm))

theorem sve_iff {v : Valuation Label} : IsSVE tree β v ↔
    v = scores (v C) ∧ v C = target β (v C) := by
  constructor
  · intro hv
    have ab := constant_targets β v
    have eq : v = scores (v C) := by
      funext i
      cases i with
      | A => exact (congrFun hv A).trans ab.1
      | B => exact (congrFun hv B).trans ab.2
      | C => rfl
    exact ⟨eq, (congrFun hv C).trans
      ((congrArg (fun w => assessment tree β w C) eq).trans (assessment_C β _))⟩
  · rintro ⟨eq, root⟩
    have ab := constant_targets β v
    funext i
    cases i with
    | A => exact (congrFun eq A).trans ab.1.symm
    | B => exact (congrFun eq B).trans ab.2.symm
    | C => exact root.trans ((assessment_C β (v C)).symm.trans
        (congrArg (fun w => assessment tree β w C) eq.symm))

theorem equilibrium : ∃ c : ℝ,
    (∀ v, IsSVE tree β v ↔ v = scores c) ∧ c = target β c ∧ 0 < c ∧ c < 2/3 := by
  obtain ⟨c, hc, hu⟩ := existsUnique_root β
  refine ⟨c, fun v => ?_, hc, (target_pos β c).trans_eq hc.symm, ?_⟩
  · constructor
    · intro hv
      obtain ⟨he, h⟩ := (sve_iff β).mp hv
      exact he.trans (congrArg scores (hu (v C) h))
    · rintro rfl
      exact (sve_iff β).mpr ⟨rfl, hc⟩
  · by_contra! h
    exact h.not_gt (hc.trans_lt ((decreasing β h).trans_lt (at_two_thirds β)))

theorem stability (p : Valuation Label) (hp : IsSVE tree β p) :
    GloballyAsymptoticallyStable univ (IsNormalizedTrajectoryOn tree β) p ∧
    LocallyExponentiallyStable univ (IsNormalizedTrajectoryOn tree β) p ∧
    GloballyAsymptoticallyStable (jointStateDomain Label) (IsJointTrajectoryOn tree β) (p, propensity tree β p) ∧
    LocallyExponentiallyStable (jointStateDomain Label) (IsJointTrajectoryOn tree β) (p, propensity tree β p) := by
  obtain ⟨peq, _⟩ := (sve_iff β).mp hp
  have constant (i : Label) (hi : i ≠ C) (w : Valuation Label) : assessment tree β w i = p i := by
    cases i with
    | A => exact (constant_targets β w).1.trans (congrFun peq A).symm
    | B => exact (constant_targets β w).2.trans (congrFun peq B).symm
    | C => exact (hi rfl).elim
  have field : oneClassField tree β C p = fun y => target β y - y := by
    funext y
    have e : Function.update p C y = scores y := by
      funext i
      cases i with
      | A => exact congrFun peq A
      | B => exact congrFun peq B
      | C => simp [scores]
    rw [oneClassField, e, assessment_C]
  have hd : HasDerivAt (oneClassField tree β C p) (deriv (target β) (p C) - 1) (p C) := by
    rw [field]
    exact (derivative β (p C)).differentiableAt.hasDerivAt.sub (hasDerivAt_id _)
  obtain ⟨c, heq, _⟩ := equilibrium β
  obtain ⟨⟨a, b⟩, stable⟩ := hp.oneClass_stability C constant hd
    (sub_neg.mpr ((slope β (p C)).trans_lt zero_lt_one))
    (fun w hw => ((heq w).mp hw).trans ((heq p).mp hp).symm)
  exact ⟨a, b, stable⟩

end CQL.ConflictingMenus.Mixed
