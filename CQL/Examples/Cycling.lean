module

public import CQL.Core.Dynamics
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The centered three-menu example

Appendix E, lines 2774–2786 and 2824–2828 (physical PDF pp. 81–82).
The indices 0, 1, 2 stand for A, B, C. The displayed table has `h = 3/2`.
The proof of E.1(i) also varies the two C payoffs together, to `h` and `-h/2`.
-/

@[expose] public section

noncomputable section

namespace CQL.Cycling

abbrev Classes := Fin 3

def ab : Finset Classes := {0, 1}
def bc : Finset Classes := {1, 2}
def onlyC : Finset Classes := {2}

def support : MenuSupport Classes where
  menus := {ab, bc, onlyC}
  support_ne := by decide
  menu_ne := by decide
  covers := by decide

private def abRow : Menu support := ⟨ab, by decide⟩
private def bcRow : Menu support := ⟨bc, by decide⟩
private def cRow : Menu support := ⟨onlyC, by decide⟩

private theorem sum_rows (f : Menu support → ℝ) :
    ∑ ω, f ω = f abRow + f bcRow + f cRow := by
  rw [show (Finset.univ : Finset (Menu support)) = {abRow, bcRow, cRow} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

/-- The equal-mass reduced tree used in the uniqueness calculation. -/
def tree (h : ℝ) : ReducedTree Classes where
  support := support
  parameters := {
    mass := fun _ => 1 / 3
    mass_pos := fun _ => by norm_num
    sum_mass := by rw [sum_rows]; norm_num
    payoff := fun i =>
      if i.1.val = ab then (if i.2.val = 0 then 0 else 1)
      else if i.1.val = bc then (if i.2.val = 1 then -1 else h)
      else -h / 2 }

/-- Appendix E.1's unperturbed payoffs, including a zero reward for A. -/
abbrev baseTree : ReducedTree Classes := tree (3 / 2)

theorem payoff_table (h : ℝ) :
    payoff0 (tree h) ab = ![0, 1, 0] ∧
    payoff0 (tree h) bc = ![0, -1, h] ∧
    payoff0 (tree h) onlyC = ![0, 0, -h / 2] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext s <;> fin_cases s
  all_goals first
    | rw [payoff0_of_notMem _ _ (by decide)]; rfl
    | rw [payoff0_of_mem _ (by change _ ∈ support.menus; decide) (by decide)]
      rfl

/-- A's share in AB and C's share in BC, at the current valuation. -/
def shares (β : Sensitivity) (v : Valuation Classes) : ℝ × ℝ :=
  (Real.sigmoid (β * (v 0 - v 1)), Real.sigmoid (β * (v 2 - v 1)))

theorem shares_mem (β : Sensitivity) (v : Valuation Classes) :
    shares β v ∈ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1 :=
  ⟨⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩,
    ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩⟩

private theorem binary_fraction (x y : ℝ) :
    Real.exp x / (Real.exp x + Real.exp y) = Real.sigmoid (x - y) := by
  rw [Real.sigmoid_def, neg_sub, Real.exp_sub]
  have hx := Real.exp_pos x
  have hy := Real.exp_pos y
  field_simp

theorem logit_rows (β : Sensitivity) (v : Valuation Classes) :
    logit β v ab = ![(shares β v).1, 1 - (shares β v).1, 0] ∧
    logit β v bc = ![0, 1 - (shares β v).2, (shares β v).2] ∧
    logit β v onlyC = ![0, 0, 1] := by
  have ha : logit β v ab 0 = (shares β v).1 := by
    simpa [logit, logitDenom, ab, shares, mul_sub] using binary_fraction (β * v 0) (β * v 1)
  have hc : logit β v bc 2 = (shares β v).2 := by
    simpa [logit, logitDenom, bc, shares, mul_sub, add_comm] using
      binary_fraction (β * v 2) (β * v 1)
  have hb₁ := sum_logit β v (ω := ab) (by decide)
  have hb₂ := sum_logit β v (ω := bc) (by decide)
  rw [show ab = {0, 1} from rfl, Finset.sum_pair (by decide)] at hb₁
  rw [show bc = {1, 2} from rfl, Finset.sum_pair (by decide)] at hb₂
  change logit β v ab 0 + logit β v ab 1 = 1 at hb₁
  change logit β v bc 1 + logit β v bc 2 = 1 at hb₂
  refine ⟨?_, ?_, ?_⟩ <;> funext s <;> fin_cases s
  · exact ha
  · change logit β v ab 1 = 1 - (shares β v).1
    rw [← ha]
    linarith
  · exact logit_of_notMem _ _ (by decide)
  · exact logit_of_notMem _ _ (by decide)
  · change logit β v bc 1 = 1 - (shares β v).2
    rw [← hc]
    linarith
  · exact hc
  all_goals norm_num [onlyC]

/-- The source's three selection masses, for every input valuation. -/
theorem propensity_eq (h : ℝ) (β : Sensitivity) (v : Valuation Classes) :
    propensity (tree h) β v =
      ![(shares β v).1 / 3, (2 - (shares β v).1 - (shares β v).2) / 3,
        (1 + (shares β v).2) / 3] := by
  obtain ⟨hab, hbc, hc⟩ := logit_rows β v
  funext s
  rw [propensity, selectionMass_eq_sum_univ]
  change ∑ ω : Menu support, 1 / 3 * logit β v ω.val s = _
  rw [sum_rows]
  change 1 / 3 * logit β v ab s + 1 / 3 * logit β v bc s + 1 / 3 * logit β v onlyC s = _
  rw [hab, hbc, hc]
  fin_cases s <;> dsimp <;> ring

/-- The source's ex ante reward contributions, including the negative singleton payoff. -/
theorem rewardMass_eq (h : ℝ) (β : Sensitivity) (v : Valuation Classes) :
    rewardMass (tree h) β v =
      ![0, ((shares β v).2 - (shares β v).1) / 3, (h * (shares β v).2 - h / 2) / 3] := by
  obtain ⟨hab, hbc, hc⟩ := logit_rows β v
  obtain ⟨uab, ubc, uc⟩ := payoff_table h
  funext s
  rw [rewardMass, profileRewardMass_eq_sum_univ]
  change ∑ ω : Menu support, 1 / 3 * logit β v ω.val s * payoff0 (tree h) ω.val s = _
  rw [sum_rows]
  change 1 / 3 * logit β v ab s * payoff0 (tree h) ab s +
    1 / 3 * logit β v bc s * payoff0 (tree h) bc s +
    1 / 3 * logit β v onlyC s * payoff0 (tree h) onlyC s = _
  rw [hab, hbc, hc, uab, ubc, uc]
  fin_cases s <;> dsimp <;> ring

/-- The nonconstant coordinates of the assessment in terms of the two shares. -/
def bValue (q r : ℝ) : ℝ := (r - q) / (2 - q - r)

def cValue (h r : ℝ) : ℝ := h * (r - 1 / 2) / (1 + r)

def recovered (h q r : ℝ) : Valuation Classes := ![0, bValue q r, cValue h r]

theorem assessment_eq (h : ℝ) (β : Sensitivity) (v : Valuation Classes) :
    assessment (tree h) β v = recovered h (shares β v).1 (shares β v).2 := by
  obtain ⟨hq, hr⟩ := shares_mem β v
  have hb : 0 < 2 - (shares β v).1 - (shares β v).2 := by linarith [hq.2, hr.2]
  have hc : 0 < 1 + (shares β v).2 := by linarith [hr.1]
  unfold assessment
  rw [propensity_eq, rewardMass_eq]
  funext s
  fin_cases s
  · exact zero_div _
  · change (_ / 3) / (_ / 3) = _ / _
    field_simp [hb.ne']
  · change (_ / 3) / (_ / 3) = _ * (_ - 1 / 2) / _
    field_simp [hc.ne']

/-- Two-way fixed-point reduction, with arbitrary proposed binary shares. -/
theorem equilibrium_share_iff (h : ℝ) (β : Sensitivity) (v : Valuation Classes) (q r : ℝ) :
    IsSVE (tree h) β v ∧ shares β v = (q, r) ↔
      v = recovered h q r ∧ shares β (recovered h q r) = (q, r) := by
  unfold IsSVE
  rw [assessment_eq]
  constructor
  · rintro ⟨hv, hp⟩
    rw [hp] at hv
    exact ⟨hv, hv ▸ hp⟩
  · rintro ⟨rfl, hp⟩
    rw [hp]
    exact ⟨rfl, rfl⟩

/-- Frequencies (A,B,C) at the centered equilibrium. -/
def frequencies : Valuation Classes := ![1 / 6, 1 / 3, 1 / 2]

@[simp] theorem shares_zero (β : Sensitivity) :
    shares β 0 = (1 / 2, 1 / 2) := by norm_num [shares]

@[simp] theorem propensity_zero (h : ℝ) (β : Sensitivity) :
    propensity (tree h) β 0 = frequencies := by
  rw [propensity_eq, shares_zero]
  norm_num [frequencies]

@[simp] theorem rewardMass_zero (h : ℝ) (β : Sensitivity) :
    rewardMass (tree h) β 0 = 0 := by
  rw [rewardMass_eq, shares_zero]
  funext s
  fin_cases s <;> dsimp <;> ring

theorem isSVE_zero (h : ℝ) (β : Sensitivity) : IsSVE (tree h) β 0 := by
  unfold IsSVE assessment
  rw [rewardMass_zero]
  funext s
  exact (zero_div _).symm

theorem jointDrift_zero (h : ℝ) (β : Sensitivity) :
    jointDrift (tree h) β (0, frequencies) = 0 := by
  have hx : frequencies ∈ positiveSimplex Classes := by
    rw [← propensity_zero h β]
    exact propensity_mem_positiveSimplex _ _ _
  exact (jointDrift_eq_zero_iff (tree h) β 0 ⟨frequencies, hx⟩).2
    ⟨isSVE_zero h β, (propensity_zero h β).symm⟩

theorem sufficientDrift_zero (h : ℝ) (β : Sensitivity) :
    sufficientDrift (tree h) β (frequencies, 0) = 0 := by
  have hv : (0 : Valuation Classes) / frequencies = 0 := funext fun _ => zero_div _
  simp [sufficientDrift, hv]

end CQL.Cycling
