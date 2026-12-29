module

public import CQL.Welfare.MixedRanking
public import CQL.Equilibrium.Elementary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# What is observed conditional on selecting C

The strict high-sensitivity branch selects C with vanishing probability.
The conditional distribution of its observations still has a definite limit.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology
namespace CQL.ScoreBoundaries
open ConflictingMenus ConflictingMenus.Label

theorem oracle_observations :
    selectionMass Mixed.tree (pureProfile oracleSelector) C = 1/2 ∧
    profileRewardMass Mixed.tree (pureProfile oracleSelector) C /
      selectionMass Mixed.tree (pureProfile oracleSelector) C = 1 ∧
    ∀ w : Menu support, (oracleSelector w).val = C → payoff0 Mixed.tree w.val C = 1 := by
  have ha := illustration_oracle_policy.1
  have hb := illustration_oracle_policy.2.1
  have hm : selectionMass Mixed.tree (pureProfile oracleSelector) C = 1/2 := by
    rw [selectionMass_eq_sum_univ, sum_menus]
    norm_num [pureProfile, Mixed.mass, ha, hb]
    rfl
  refine ⟨hm,?_,?_⟩
  · rw [hm, profileRewardMass_eq_sum_univ, sum_menus]
    norm_num [pureProfile, Mixed.mass, ha, hb, show menuAC.val = ac from rfl]
    norm_num [illustration]
  · intro w hw
    rcases menu_cases w with rfl | rfl
    · exact Mixed.payoff_ac_C
    · exact False.elim (Label.noConfusion (hb.symm.trans hw))

theorem indifference (q : ℝ) (hq : 0 ≤ q) :
    1 / (1 + q) = 2/3 ↔ q = 1/2 := by
  rw [div_eq_iff (by linarith only [hq] : (1:ℝ) + q ≠ 0)]
  constructor <;> intro h <;> linarith

theorem observed_share (β : Sensitivity) {v : Valuation Label} (hv : IsSVE illustration.tree β v) :
    conditionalWeight illustration.tree β v C menuAC = v C ∧
    conditionalWeight illustration.tree β v C menuBC = 1 - v C := by
  let w := conditionalWeight illustration.tree β v C
  have hw : w menuAC + w menuBC = 1 :=
    (sum_menus w).symm.trans (sum_conditionalWeight_univ illustration.tree β v C)
  have he : menusFor illustration.tree.support C = Finset.univ := by
    ext ω
    simp only [mem_menusFor, Finset.mem_univ, iff_true]
    rcases menu_cases ω with rfl | rfl <;> decide
  have hc : v C = assessment illustration.tree β v C := congrFun hv C
  rw [assessment_eq_weightedSum, he, sum_menus, show menuAC.val = ac from rfl,
    show menuBC.val = bc from rfl, Family.payoff_ac_C, Family.payoff_bc_C] at hc
  change v C = w menuAC * 1 + w menuBC * 0 at hc
  change w menuAC = v C ∧ w menuBC = 1 - v C
  constructor <;> linarith only [hc,hw]

theorem rare_observations {v : Sensitivity → Valuation Label}
    (hv : ∀ β, IsSVE illustration.tree β (v β)) :
    (∀ β, 0 < propensity illustration.tree β (v β) C) ∧
    Tendsto (fun β => propensity illustration.tree β (v β) C) atTop (𝓝 0) ∧
    Tendsto (fun β => conditionalWeight illustration.tree β (v β) C menuAC) atTop (𝓝 0) ∧
    Tendsto (fun β => conditionalWeight illustration.tree β (v β) C menuBC) atTop (𝓝 1) := by
  obtain ⟨hv',_,_,_,ha,hb,hp,_⟩ := Illustration.limiting_policy v hv
  have hz : selectionMass illustration.tree (pureProfile outsideSelector) C = 0 := by
    rw [selectionMass_eq_sum_univ, sum_menus]
    simp [pureProfile,ha,hb]
  have hc : Tendsto (fun β => v β C) atTop (𝓝 0) := tendsto_pi_nhds.mp hv' C
  refine ⟨fun β => propensity_pos _ _ _ _,?_,?_,?_⟩
  · rw [← hz]
    exact ((continuous_selectionMass_profile illustration.tree C).tendsto _).comp hp
  · exact hc.congr fun β => (observed_share β (hv β)).1.symm
  · have hh := hc.const_sub 1
    rw [sub_zero] at hh
    exact hh.congr fun β => (observed_share β (hv β)).2.symm

end CQL.ScoreBoundaries
