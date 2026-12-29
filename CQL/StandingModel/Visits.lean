module

public import CQL.StandingModel.Simplex
public import CQL.Core.Assessment
public import CQL.Core.HarmonicIdentities
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # The initial weights, visit convention, and the two different reward quantities -/

@[expose] public section
noncomputable section
namespace CQL.StandingModel

open Set Filter
open scoped Topology

variable {S : Type*} [Fintype S] [DecidableEq S]

theorem reduced (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) (s : S) :
    0 < availability T s ∧ 0 < propensity T β v s ∧
    propensity T β v s = ∑ m ∈ menusFor T.support s,
      T.parameters.mass m * logit β v m.val s ∧
    rewardMass T β v s = ∑ m ∈ menusFor T.support s,
      T.parameters.mass m * logit β v m.val s * payoff0 T m.val s ∧
    assessment T β v s = rewardMass T β v s / propensity T β v s :=
  ⟨availability_pos ..,propensity_pos ..,rfl,rfl,rfl⟩

theorem experiment (κ : Prior S) (v₀ : Valuation S)
    (c : ℕ → S) (r : ℕ → ℝ) (k : ℕ) (s : S) :
    let v := learningValuation κ v₀ c r
    let x := learningFrequency κ c
    let n := visitsBefore c k s
    (n:ℝ) = ∑ j ∈ Finset.range k, visitIndicator c j s ∧
    v 0 = v₀ ∧ gain κ c k s = 1 / (κ.val s + n + 1) ∧
    v (k+1) s = v k s + visitIndicator c k s * gain κ c k s * (r k - v k s) ∧
    v k s = (κ.val s * v₀ s + ∑ j ∈ Finset.range k, visitIndicator c j s * r j) /
      (κ.val s + n) ∧
    x k s = (κ.val s + n) / (priorMass κ + k) ∧
    x k ∈ intrinsicInterior ℝ (probabilities S) ∧ commonGain κ k = 1 / (priorMass κ + k + 1) :=
  ⟨visitsBefore_eq_sum_indicator ..,rfl,rfl,learningValuation_succ ..,
    learningValuation_eq_sampleAverage ..,rfl,
    (interior_iff _).mpr (learningFrequency_mem_positiveSimplex ..),rfl⟩

omit [DecidableEq S] in
theorem prior_disappears (κ : Prior S) (s : S) :
    Tendsto (fun n : ℕ => κ.val s / (priorMass κ + n)) atTop (𝓝 0) :=
  (tendsto_atTop_add_const_left atTop (priorMass κ) tendsto_natCast_atTop_atTop).const_div_atTop _

omit [Fintype S] in
theorem prior_vanishes_on_visits (κ : Prior S) (c : ℕ → S) (s : S)
    (h : Tendsto (fun k => visitsBefore c k s) atTop atTop) :
    Tendsto (fun k => κ.val s / (κ.val s + visitsBefore c k s)) atTop (𝓝 0) :=
  (tendsto_atTop_add_const_left atTop (κ.val s)
    (tendsto_natCast_atTop_atTop.comp h)).const_div_atTop _

end CQL.StandingModel
