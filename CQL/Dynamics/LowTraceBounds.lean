module

public import CQL.Dynamics.LowTraceDiagonal
public import CQL.Dynamics.LowTraceSpectrum
public import CQL.Equilibrium.LowTraceDeficit
public import CQL.Equilibrium.SingletonHitEquilibria
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# December D.11, equation (D.14)

The shift bound uses the unshifted range and the product of the minimum
singleton and competitive masses. The trace argument works at every
valuation with the prescribed spectral bound.
-/

@[expose] public section
noncomputable section

open Finset
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (h : Assumptions T) {z : ℝ} {β : Sensitivity} {v : Valuation S}

def lowTraceGap (z : ℝ) : ℝ := |z| * leastSingletonMass T - payoffRange T

theorem lowTraceGap_pos (hz : z < -payoffRange T / hittingGap T h) :
    0 < lowTraceGap T z := by
  obtain ⟨ω,hω⟩ := competitiveRows_nonempty T h
  have hp : leastCompetitiveMass T h ≤ 1 :=
    (leastCompetitiveMass_le T h ω (mem_filter.mp hω).2).trans
      ((single_le_sum (f := T.parameters.mass) (fun ν _ => (T.parameters.mass_pos ν).le)
        (mem_univ ω)).trans_eq T.parameters.sum_mass)
  have he : hittingGap T h ≤ leastSingletonMass T :=
    mul_le_of_le_one_right (leastSingletonMass_pos T h).le hp
  rw [lowTraceGap, sub_pos]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left he (abs_nonneg z))
  rw [abs_of_neg (low_shift_negative T h hz)]
  linarith only [(lt_div_iff₀ (hittingGap_pos T h)).mp hz]

/-- The uniform upper bound for any randomized policy, before
specializing to logit or an equilibrium. -/
theorem low_shift_mean_upper (hz : z < -payoffRange T / hittingGap T h)
    (q : ChoiceProfile T.support) (i : S) :
    baseMean (shift T z) q i ≤ maximumPayoff T - |z| * leastSingletonMass T := by
  have share : leastSingletonMass T ≤ singletonShare T q i := by
    refine (le_div_iff₀ (selection_pos_of_singletons T h.singleton q i)).mpr ?_
    exact (mul_le_of_le_one_right (leastSingletonMass_pos T h).le
      ((selectionMass_le_availability T q i).trans (availability_le_one T i))).trans
        (leastSingletonMass_le T i)
  have eq : baseMean (shift T z) q i = baseMean T q i + singletonShare T q i * z := by
    rw [baseMean, profileRewardMass_singletonShift]
    change (profileRewardMass T q i + mass0 T {i} * z) / selectionMass T q i =
      profileRewardMass T q i / selectionMass T q i + mass0 T {i} / selectionMass T q i * z
    ring
  have neg := low_shift_negative T h hz
  rw [eq, abs_of_neg neg]
  linarith only [(baseMean_range T h q i).2, mul_le_mul_of_nonpos_right share neg.le]

theorem low_shift_assessment_surplus (hz : z < -payoffRange T / hittingGap T h)
    (β : Sensitivity) (v : Valuation S) (i : S) (ω : Menu T.support)
    (hω : ω ∈ competitive T i) :
    lowTraceGap T z ≤ payoff0 (shift T z) ω.val i - assessment (shift T z) β v i := by
  have upper : assessment (shift T z) β v i ≤ maximumPayoff T - |z| * leastSingletonMass T :=
    low_shift_mean_upper T h hz (logitProfile T.support β v) i
  rw [shifted_competitive T hω z, lowTraceGap, payoffRange]
  linarith only [upper, minimum_le_payoff T i ω ((mem_competitive T).mp hω).1]

/-- D.14 with arbitrary tie breaking. No spectral gap away from the
imaginary axis is assumed. -/
theorem low_trace_bound (hz : z < -payoffRange T / hittingGap T h) (hβ : 0 < (β : ℝ))
    (hn : ∀ w ∈ complexCharacteristicRoots (normalizedJacobian (shift T z) β v), w.re ≤ 0)
    {a : Selector T.support} (ha : IsModalSelector (logitProfile T.support β v) a) :
    selectorDeficit T (logitProfile T.support β v) a ≤
      (Fintype.card S : ℝ) / ((β : ℝ) * lowTraceGap T z) := by
  have hd := lowTraceGap_pos T h hz
  have hu := assessment_trace_le_card _ _ _ hn
  rw [assessment_trace_diagonal] at hu
  apply (le_div_iff₀ (mul_pos hβ hd)).mpr
  rw [mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (selectorDeficit_le T _ a ha)
    (mul_pos hβ hd).le) (le_trans ?_ hu)
  rw [mul_sum]
  exact sum_le_sum fun i _ => assessment_diagonal_lower (shift T z) β v i hd.le
    (low_shift_assessment_surplus T h hz β v i)

/-- Equation (D.14), displaying the finite maximum directly. -/
theorem low_trace_weighted_max (hz : z < -payoffRange T / hittingGap T h)
    (hβ : 0 < (β : ℝ))
    (hn : ∀ w ∈ complexCharacteristicRoots (normalizedJacobian (shift T z) β v), w.re ≤ 0) :
    (∑ ω : Menu T.support, T.parameters.mass ω *
      (1 - ω.val.sup' (T.support.menu_ne ω.val ω.property) (logit β v ω.val))) ≤
        (Fintype.card S : ℝ) / ((β : ℝ) * (|z| * leastSingletonMass T - payoffRange T)) := by
  obtain ⟨a,ha⟩ := modalSelector_exists (logitProfile T.support β v)
  refine le_trans (sum_le_sum ?_) (low_trace_bound T h hz hβ hn ha)
  intro ω _
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (le_sup' (logit β v ω.val) (a ω).property) 1) (T.parameters.mass_pos ω).le

end CQL.HighSingleton
