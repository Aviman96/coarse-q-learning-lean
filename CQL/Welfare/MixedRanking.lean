module

public import CQL.Welfare.MixedLimits
public import CQL.Welfare.IllustrationLimit
public import CQL.Equilibrium.PrimitiveCovariance
import Mathlib.Tactic.Linarith

/-!
# The sign of payoff crowding and the two-menu ranking

December 24, lines 1262–1287. The strictly positive covariance holds at
every finite sensitivity and every finite valuation. The alternative
weights here describe the ranking and its policy limit only.
-/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace CQL.ConflictingMenus.Mixed
open Label

theorem positive_covariance (β : Sensitivity) (v : Valuation Label) :
    0 < payoffCrowdingCovariance tree β v C A := by
  let w := conditionalWeight tree β v C
  have hw : w menuAC + w menuBC = 1 :=
    (sum_menus w).symm.trans (sum_conditionalWeight_univ tree β v C)
  have hp : 0 < w menuAC := (conditionalWeight_pos_iff tree β v C menuAC).2 (by decide)
  have hq : 0 < w menuBC := (conditionalWeight_pos_iff tree β v C menuBC).2 (by decide)
  have hA := (logit_pos_iff β v ac A).2 (by decide)
  have ha : logit β v bc A = 0 := logit_of_notMem _ _ (by decide)
  have he : payoffCrowdingCovariance tree β v C A = w menuAC * w menuBC * logit β v ac A := by
    change finiteCovariance w _ _ = _
    simp only [finiteCovariance, finiteExpectation, sum_menus, show menuAC.val = ac from rfl,
      show menuBC.val = bc from rfl, payoff_ac_C, payoff_bc_C, ha]
    rw [show w menuBC = 1 - w menuAC by linarith only [hw]]
    ring
  exact he.symm ▸ mul_pos (mul_pos hp hq) hA

theorem weighted_strict :
    IsStrictSelector support (scores (5/8 * 1 + 3/8 * 0)) oracleSelector := by
  intro ω r hr hne
  rcases menu_cases ω with rfl | rfl <;> simp [oracleSelector] at hne ⊢ <;>
    cases r <;> norm_num [menuAC, menuBC, ac, bc, scores] at *

theorem weighted_policy :
    Tendsto (fun β => logitProfile support β (scores (5/8))) atTop
      (𝓝 (pureProfile oracleSelector)) ∧
    Tendsto (fun β => welfare tree (logitProfile support β (scores (5/8)))) atTop
      (𝓝 (5/6)) := by
  have strict := weighted_strict
  rw [show (5:ℝ)/8 * 1 + 3/8 * 0 = 5/8 by norm_num] at strict
  have h := strict.tendsto_logitProfile_of_scores
    (tendsto_const_nhds (x := scores (5/8)))
  refine ⟨h, ?_⟩
  rw [← welfare_oracleSelector]
  exact ((continuous_welfare tree).tendsto _).comp h

theorem low_no_strict (c : ℝ) :
    ¬ IsStrictSelector support (illustration.scores c) oracleSelector := by
  intro h
  have ha := h menuAC A (by decide) (by decide)
  have hb := h menuBC C (by decide) (by decide)
  change 3/5 < c at ha
  change c < 2/5 at hb
  linarith only [ha, hb]

end CQL.ConflictingMenus.Mixed
