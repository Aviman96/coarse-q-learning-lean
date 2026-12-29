module

public import CQL.Core.ObjectiveReduction
public import CQL.Examples.Cycling
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Five objective alternatives realizing the centered three-menu example

Appendix E, lines 2774–2786, physical PDF p. 81. Each supported physical menu
contains one representative of each of its represented classes. The finite A.1
reduction therefore recovers its five incidence payoffs for every fixed
within-class implementation kernel.
-/

@[expose] public section

noncomputable section

namespace CQL.Cycling.Objective

open MeasureTheory

/-- Order of the alternatives: A in AB, B in AB, B in BC, C in BC, C in the singleton. -/
abbrev Alternatives := Fin 5

def classOf : Alternatives → Classes := ![0, 1, 1, 2, 2]

def meanReward (h : ℝ) : Alternatives → ℝ := ![0, 1, -1, h, -h/2]

def physicalAB : PhysicalMenu Alternatives := ⟨{0, 1}, by decide⟩
def physicalBC : PhysicalMenu Alternatives := ⟨{2, 3}, by decide⟩
def physicalC : PhysicalMenu Alternatives := ⟨{4}, by decide⟩

theorem class_images :
    physicalAB.val.image classOf = ab ∧ physicalBC.val.image classOf = bc ∧
      physicalC.val.image classOf = onlyC := by decide

theorem representatives_table :
    representatives classOf physicalAB 0 = {0} ∧ representatives classOf physicalAB 1 = {1} ∧
    representatives classOf physicalBC 1 = {2} ∧ representatives classOf physicalBC 2 = {3} ∧
    representatives classOf physicalC 2 = {4} := by decide

/-- A physical-menu distribution on all nonempty subsets of the five alternatives. -/
def physicalMass (ψ : PhysicalMenu Alternatives) : ℝ :=
  (if ψ = physicalAB then 1/3 else 0) + (if ψ = physicalBC then 1/3 else 0) +
  (if ψ = physicalC then 1/3 else 0)

private theorem sum_physicalMass_mul (f : PhysicalMenu Alternatives → ℝ) :
    ∑ ψ, physicalMass ψ * f ψ =
      1/3 * f physicalAB + 1/3 * f physicalBC + 1/3 * f physicalC := by
  simp [physicalMass, add_mul, ite_mul, Finset.sum_add_distrib]

/-- A concrete original model is obtained by taking `uniformKernel classOf`. All fixed
kernels agree on the positive-mass rows because the representatives are singletons. -/
def model (h : ℝ) (K : WithinClassKernel classOf) : ObjectiveModel Alternatives Classes where
  classOf := classOf
  mass := physicalMass
  mass_nonneg ψ := by unfold physicalMass; split_ifs <;> norm_num
  sum_mass := by
    simpa only [mul_one, show 1 / (3 : ℝ) + 1/3 + 1/3 = 1 by norm_num] using
      sum_physicalMass_mul (fun _ => 1)
  implementation := K
  mean := meanReward h

/-- One deterministic reward law for each objective alternative. -/
def rewardLaw (h : ℝ) (a : Alternatives) : Measure ℝ := Measure.dirac (meanReward h a)

theorem rewardLaw_integrable (h : ℝ) (a : Alternatives) :
    IsProbabilityMeasure (rewardLaw h a) ∧
      Integrable (fun r : ℝ => r) (rewardLaw h a) ∧
      Integrable (fun r : ℝ => r ^ 2) (rewardLaw h a) := by
  unfold rewardLaw
  exact ⟨inferInstance, integrable_dirac (by simp), integrable_dirac (by simp)⟩

theorem rewardLaw_moments (h : ℝ) (a : Alternatives) :
    (∫ r, r ∂rewardLaw h a) = meanReward h a ∧
    (∫ r, r ^ 2 ∂rewardLaw h a) = (meanReward h a) ^ 2 := by
  simp [rewardLaw]

theorem base_secondMoment_bound (a : Alternatives) :
    (∫ r, r ^ 2 ∂rewardLaw (3/2) a) ≤ 9/4 := by
  rw [(rewardLaw_moments _ _).2]
  fin_cases a <;> norm_num [meanReward]

private theorem physicalMass_pos_iff (ψ : PhysicalMenu Alternatives) :
    0 < physicalMass ψ ↔ ψ = physicalAB ∨ ψ = physicalBC ∨ ψ = physicalC := by
  unfold physicalMass
  split_ifs <;> simp_all
  norm_num

theorem all_active (h : ℝ) (K : WithinClassKernel classOf) (s : Classes) :
    s ∈ (model h K).activeLabels := by
  rw [ObjectiveModel.mem_activeLabels]
  fin_cases s
  · exact ⟨physicalAB, (physicalMass_pos_iff _).2 (.inl rfl), by change 0 ∈ physicalAB.val.image classOf; decide⟩
  · exact ⟨physicalAB, (physicalMass_pos_iff _).2 (.inl rfl), by change 1 ∈ physicalAB.val.image classOf; decide⟩
  · exact ⟨physicalC, (physicalMass_pos_iff _).2 (.inr (.inr rfl)), by change 2 ∈ physicalC.val.image classOf; decide⟩

def activeEquiv (h : ℝ) (K : WithinClassKernel classOf) : (model h K).ActiveClass ≃ Classes where
  toFun := Subtype.val
  invFun s := ⟨s, all_active h K s⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem mean_single {ψ : PhysicalMenu Alternatives} {s : Classes} {a : Alternatives}
    (h : ℝ) (K : WithinClassKernel classOf) (ha : representatives classOf ψ s = {a}) :
    physicalMean K (meanReward h) ψ s = meanReward h a := by
  have havail := (representatives_nonempty_iff classOf ψ s).1 (ha ▸ Finset.singleton_nonempty a)
  have hk := K.sum_one ψ s havail
  rw [ha, Finset.sum_singleton] at hk
  simp [physicalMean, ha, hk]

/-- In a positive-mass physical menu, its class mean is the displayed reduced incidence
payoff. Both sides extend by zero on unavailable labels. -/
theorem physicalMean_eq {ψ : PhysicalMenu Alternatives} (hψ : 0 < physicalMass ψ)
    (h : ℝ) (K : WithinClassKernel classOf) :
    physicalMean K (meanReward h) ψ = payoff0 (tree h) (ψ.val.image classOf) := by
  obtain ⟨hab, hbc, hc⟩ := class_images
  obtain ⟨mAB, mBC, mC⟩ := payoff_table h
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := representatives_table
  rcases (physicalMass_pos_iff _).1 hψ with rfl | rfl | rfl
  · rw [hab, mAB]
    funext s
    fin_cases s
    · exact mean_single h K h₀
    · exact mean_single h K h₁
    · simp [physicalMean, show representatives classOf physicalAB 2 = ∅ by decide]
  · rw [hbc, mBC]
    funext s
    fin_cases s
    · simp [physicalMean, show representatives classOf physicalBC 0 = ∅ by decide]
    · exact mean_single h K h₂
    · exact mean_single h K h₃
  · rw [hc, mC]
    funext s
    fin_cases s
    · simp [physicalMean, show representatives classOf physicalC 0 = ∅ by decide]
    · simp [physicalMean, show representatives classOf physicalC 1 = ∅ by decide]
    · exact mean_single h K h₄

/-- The probability of each raw class menu, including unsupported ones. -/
theorem fiber_mass0 (h : ℝ) (ν : Finset Classes) :
    (∑ ψ : PhysicalMenu Alternatives with ψ.val.image classOf = ν, physicalMass ψ) =
      mass0 (tree h) ν := by
  rw [Finset.sum_filter]
  have row : ∀ ψ, (if ψ.val.image classOf = ν then physicalMass ψ else 0) =
      physicalMass ψ * (if ψ.val.image classOf = ν then (1:ℝ) else 0) := by
    intro ψ
    split <;> simp
  simp_rw [row]
  rw [sum_physicalMass_mul, class_images.1, class_images.2.1, class_images.2.2]
  have h₁ : ab ≠ bc := by decide
  have h₂ : ab ≠ onlyC := by decide
  have h₃ : bc ≠ onlyC := by decide
  by_cases ha : ab = ν
  · subst ν
    rw [mass0_of_mem _ (show ab ∈ support.menus by decide)]
    simp [tree, h₁.symm, h₂.symm]
  by_cases hb : bc = ν
  · subst ν
    rw [mass0_of_mem _ (show bc ∈ support.menus by decide)]
    simp [tree, h₁, h₃.symm]
  by_cases hc : onlyC = ν
  · subst ν
    rw [mass0_of_mem _ (show onlyC ∈ support.menus by decide)]
    simp [tree, h₂, h₃]
  have hm : ν ∉ support.menus := by simp [support, Ne.symm ha, Ne.symm hb, Ne.symm hc]
  simp [mass0_of_notMem (tree h) hm, ha, hb, hc]

/-- The canonical A.1 reduction has the same zero-extended masses as the centered tree,
under the original A, B and C labels. -/
theorem reduced_mass_eq (h : ℝ) (K : WithinClassKernel classOf)
    (ω : Finset (model h K).ActiveClass) :
    mass0 (model h K).reducedTree ω = mass0 (tree h) ((model h K).originalMenu ω) := by
  rw [ObjectiveModel.reduced_mass0_original]
  exact fiber_mass0 h _

theorem reduced_support_iff (h : ℝ) (K : WithinClassKernel classOf)
    (ω : Finset (model h K).ActiveClass) :
    ω ∈ (model h K).reducedSupport.menus ↔ (model h K).originalMenu ω ∈ support.menus := by
  change ω ∈ (model h K).reducedTree.support.menus ↔ _ ∈ (tree h).support.menus
  rw [← mass0_pos_iff, reduced_mass_eq, mass0_pos_iff]

/-- All five supported payoffs obtained by the canonical reduction match the table. -/
theorem reduced_payoff_eq (h : ℝ) (K : WithinClassKernel classOf)
    {ω : Finset (model h K).ActiveClass} {s : (model h K).ActiveClass}
    (hω : ω ∈ (model h K).reducedSupport.menus) (hs : s ∈ ω) :
    payoff0 (model h K).reducedTree ω s = payoff0 (tree h) ((model h K).originalMenu ω) s.val := by
  let D := model h K
  let ν := D.originalMenu ω
  let u := payoff0 (tree h) ν s.val
  rw [ObjectiveModel.reduced_incidence_mean _ hω hs]
  apply (div_eq_iff ((D.mem_reducedSupport ω).1 hω).ne').2
  rw [mul_comm, D.fiberMass_eq_original, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ψ hψ
  by_cases hz : D.mass ψ = 0
  · change D.mass ψ * _ = D.mass ψ * _
    rw [hz, zero_mul, zero_mul]
  have hp : 0 < physicalMass ψ := lt_of_le_of_ne (D.mass_nonneg ψ) (Ne.symm hz)
  have hmenu : ψ.val.image classOf = ν := (Finset.mem_filter.mp hψ).2
  change physicalMass ψ * physicalMean K (meanReward h) ψ s.val = physicalMass ψ * u
  rw [physicalMean_eq hp]
  exact congrArg (physicalMass ψ * ·) (congrArg (fun m => payoff0 (tree h) m s.val) hmenu)

end CQL.Cycling.Objective
