module

public import CQL.Equilibrium.LowTraceDeficit
public import CQL.Equilibrium.SingletonFrozen
public import CQL.Equilibrium.GroupThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# December D.11, comparison with a pure selector

Lines 4854–4869. The consistency equations give an exact residual.
The comparison with the shifted incidence range holds for every selector,
before using maximal probabilities or spectral information.
-/

@[expose] public section
noncomputable section

open Finset
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)
  (h : Assumptions T) (a : Selector T.support) {z : ℝ} {β : Sensitivity} {v : Valuation S}

include h

theorem selector_residual (hv : IsSVE (shift T z) β v) (i : S) :
    v i - selectorValues T a z i =
      (∑ ω ∈ menusFor T.support i, T.parameters.mass ω *
        (logit β v ω.val i - (pureProfile a).val ω i) *
        (payoff0 (shift T z) ω.val i - selectorValues T a z i)) / propensity T β v i := by
  let q := logitProfile T.support β v
  let w := selectorValues T a z i
  have bal : v i * propensity T β v i = profileRewardMass (shift T z) q i := by
    rw [congrFun hv i]
    exact assessment_mul_propensity (shift T z) β v i
  have frozen : w * selectionMass T (pureProfile a) i =
      profileRewardMass (shift T z) (pureProfile a) i := selectorValues_balance T h.singleton a z i
  apply (eq_div_iff (propensity_pos T β v i).ne').mpr
  calc
    _ = (profileRewardMass (shift T z) q i - w * propensity T β v i) -
          (profileRewardMass (shift T z) (pureProfile a) i - w * selectionMass T (pureProfile a) i) := by
      rw [← bal, ← frozen, sub_self, sub_zero, sub_mul]
    _ = _ := by
      simp only [profileRewardMass, propensity, selectionMass, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl ?_
      intro ω _
      dsimp only [q, w, logitProfile, shift, singletonShift]
      ring

theorem selectorValues_range (z : ℝ) (i : S) :
    minimumPayoff (shift T z) ≤ selectorValues T a z i ∧
      selectorValues T a z i ≤ maximumPayoff (shift T z) := by
  have b := unshifted_sum_bounds (shift T z) (pureProfile a) {i}
  simp only [groupSelection, sum_singleton, ← selectorValues_balance T h.singleton] at b
  have p := selection_pos_of_singletons (shift T z) h.singleton (pureProfile a) i
  exact ⟨(mul_le_mul_iff_left₀ p).mp ((mul_comm _ _).trans_le b.1),
    (mul_le_mul_iff_left₀ p).mp (b.2.trans_eq (mul_comm _ _))⟩

theorem selector_error_le_deficit (hv : IsSVE (shift T z) β v) :
    ‖v - selectorValues T a z‖ ≤
      selectorDeficit T (logitProfile T.support β v) a * payoffRange (shift T z) /
        leastSingletonMass T := by
  let q := logitProfile T.support β v
  let R := payoffRange (shift T z)
  have hR : 0 ≤ R := by
    obtain ⟨i,_⟩ := classes_nonempty T
    have hh := selectorValues_range T h a z i
    exact sub_nonneg.mpr (hh.1.trans hh.2)
  have hmass (ω : Menu T.support) :
      0 ≤ T.parameters.mass ω * (1 - q.val ω (a ω).val) :=
    mul_nonneg (T.parameters.mass_pos ω).le (sub_nonneg.mpr (q.le_one ω _))
  have hnum := mul_nonneg (sum_nonneg (s := univ) (fun ω _ => hmass ω)) hR
  have hq := leastSingletonMass_pos T h
  refine (pi_norm_le_iff_of_nonneg (div_nonneg hnum hq.le)).mpr ?_
  intro i
  have hp : leastSingletonMass T ≤ propensity T β v i :=
    (leastSingletonMass_le T i).trans (singletonMass_le_selection T h q i)
  rw [Pi.sub_apply, Real.norm_eq_abs, selector_residual T h a hv i, abs_div,
    abs_of_pos (propensity_pos T β v i)]
  refine le_trans ?_ (div_le_div_of_nonneg_left hnum hq hp)
  apply div_le_div_of_nonneg_right _ (propensity_pos T β v i).le
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (menusFor T.support i))
    (fun ω _ _ => mul_nonneg (hmass ω) hR))
  refine sum_le_sum ?_
  intro ω hω
  have bounds := selectorValues_range T h a z i
  have hi := mem_menusFor.mp hω
  have hr : |payoff0 (shift T z) ω.val i - selectorValues T a z i| ≤ R := by
    dsimp only [R, payoffRange]
    exact abs_le.mpr ⟨by linarith only [bounds.2, minimum_le_payoff (shift T z) i ω hi],
      sub_le_sub (payoff_le_maximum (shift T z) i ω hi) bounds.1⟩
  rw [abs_mul, abs_mul, abs_of_pos (T.parameters.mass_pos ω)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (modal_coordinate_bound q a ω i)
    (T.parameters.mass_pos ω).le) hr (abs_nonneg _) (hmass ω)

end CQL.HighSingleton
