module

public import CQL.Equilibrium.HighSensitivity
public import CQL.Welfare.ConflictingMenus

/-! December 24, line 634, footnote 20, physical p. 17. The two equally
likely menus and their payoffs are specified at lines 1253–1256, physical p. 31.
Use the same labels and menus as the welfare example. Here b = 3/5 = a. -/

@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace CQL.ConflictingMenus.TiedExample

open Label

/-- The equilibrium valuation (3/5, 3/5, 1/2) in order A, B, C. -/
def value : Valuation Label := fun s => if s = C then 1 / 2 else 3 / 5

/-- The incidence table at equality of the two winners' payoffs. -/
def rowPayoff (ω : Finset Label) (s : Label) : ℝ :=
  if s = C then (if ω = ac then 1 else 0) else 3 / 5

/-- Equal probabilities on AC and BC. -/
abbrev tree : ReducedTree Label where
  support := support
  parameters := {
    mass := fun _ => 1 / 2
    mass_pos := by intro; norm_num
    sum_mass := by rw [sum_menus]; norm_num
    payoff := restrictIncidences support rowPayoff }

theorem data :
    tree.parameters.mass menuAC = 1 / 2 ∧ tree.parameters.mass menuBC = 1 / 2 ∧
    payoff0 tree ac A = 3 / 5 ∧ payoff0 tree bc B = 3 / 5 ∧
    payoff0 tree ac C = 1 ∧ payoff0 tree bc C = 0 := by
  have pay (ω : Menu support) (s : Label) (hs : s ∈ ω.val) :
      payoff0 tree ω.val s = rowPayoff ω.val s := payoff0_of_mem tree ω.property hs
  refine ⟨rfl, rfl, (pay menuAC A (by decide)).trans rfl, (pay menuBC B (by decide)).trans rfl,
    (pay menuAC C (by decide)).trans ?_, (pay menuBC C (by decide)).trans ?_⟩
  · simp [menuAC, rowPayoff]
  · simp [menuBC, rowPayoff, ac_ne_bc.symm]

def selector : Selector support := fun ω =>
  ⟨if ω = menuAC then A else B, by rcases menu_cases ω with rfl | rfl <;> decide⟩

theorem strict : IsStrictSelector support value selector := by
  intro ω s hs hne
  rcases menu_cases ω with rfl | rfl <;> cases s <;>
    first | exact (hne (by decide)).elim | exact ((by decide : ¬ _) hs).elim |
      exact (by norm_num : (1 / 2 : ℝ) < 3 / 5)

/-- The two conditional logits for C agree exactly at the displayed vector. -/
theorem equal_logit (β : Sensitivity) :
    logit β value ac C = logit β value bc C := by
  rw [logit_of_mem _ _ (show C ∈ ac by decide), logit_of_mem _ _ (show C ∈ bc by decide),
    logitDenom, logitDenom, sum_ac, sum_bc]
  rfl

/-- Even when the propensity is small, the observation weights of C are equal. -/
theorem equal_weight (β : Sensitivity) (ω : Menu support) :
    conditionalWeight tree β value C ω = 1 / 2 := by
  have freq : propensity tree β value C = logit β value ac C := by
    unfold propensity
    rw [selectionMass_eq_sum_univ, sum_menus]
    change 1 / 2 * logit β value ac C + 1 / 2 * logit β value bc C = _
    rw [equal_logit]
    ring
  have hq : logit β value ω.val C = logit β value ac C := by
    rcases menu_cases ω with rfl | rfl
    · rfl
    · exact (equal_logit β).symm
  have pos := (logit_pos_iff β value ac C).mpr (by decide)
  rw [conditionalWeight, freq, hq, mul_div_cancel_right₀ _ pos.ne']

/-- The same valuation is an exact smooth equilibrium for every finite
nonnegative sensitivity, including zero. -/
theorem equilibrium (β : Sensitivity) : IsSVE tree β value := by
  apply Eq.symm
  funext s
  rw [assessment_eq_weightedSum]
  by_cases hs : s = C
  · subst s
    have hmenus : menusFor support C = Finset.univ := by
      exact Finset.eq_univ_of_forall fun ω => mem_menusFor.mpr (by
        rcases menu_cases ω with rfl | rfl <;> decide)
    obtain ⟨_, _, _, _, hAC, hBC⟩ := data
    rw [hmenus, sum_menus, equal_weight, equal_weight]
    change 1 / 2 * payoff0 tree ac C + 1 / 2 * payoff0 tree bc C = 1 / 2
    rw [hAC, hBC]
    ring
  · calc
      _ = ∑ ω ∈ menusFor tree.support s, conditionalWeight tree β value s ω * value s := by
        apply Finset.sum_congr rfl
        intro ω hω
        have hp : payoff0 tree ω.val s = rowPayoff ω.val s :=
          payoff0_of_mem tree ω.property (mem_menusFor.mp hω)
        simp only [hp, rowPayoff, value, ite_eq_right hs]
      _ = _ := by rw [← Finset.sum_mul, sum_conditionalWeight, one_mul]

/-- At the tied winning scores C is a strict loser on each menu. Its actual
choice probabilities on both menus tend to zero. -/
theorem loses (ω : Menu support) :
    value C < value (selector ω).val ∧
      Tendsto (fun β : Sensitivity => logit β value ω.val C) atTop (𝓝 0) := by
  have hC : C ∈ ω.val := by rcases menu_cases ω with rfl | rfl <;> decide
  have hne : C ≠ (selector ω).val := by rcases menu_cases ω with rfl | rfl <;> decide
  refine ⟨strict ω C hC hne, ?_⟩
  have ht := tendsto_pi_nhds.mp
    (tendsto_pi_nhds.mp (tendsto_subtype_rng.mp strict.tendsto_logitProfile) ω) C
  simpa only [pureProfile_apply, ite_eq_right hne, logitProfile] using ht

/-- Footnote 20, including its menu-wise strict VE interpretation. -/
theorem footnote :
    value A = 3 / 5 ∧ value B = 3 / 5 ∧ value C = 1 / 2 ∧
    value ∈ veSet tree ∧ MenuWiseStrict tree.support value ∧
    (∀ β : Sensitivity, IsSVE tree β value) ∧
    (∀ ω : Menu tree.support, value C < value (selector ω).val ∧
      Tendsto (fun β : Sensitivity => logit β value ω.val C) atTop (𝓝 0)) := by
  have h : IsLSVE tree value :=
    ⟨fun n => n, fun _ => value, tendsto_natCast_atTop_atTop, fun _ => equilibrium _,
      tendsto_const_nhds⟩
  exact ⟨rfl, rfl, rfl, lsveSet_subset_veSet tree h,
    (menuWiseStrict_iff_exists_strictSelector _ _).mpr ⟨selector, strict⟩, equilibrium, loses⟩

end CQL.ConflictingMenus.TiedExample
