module

public import CQL.Prominence.PhysicalMarket
import Mathlib.Tactic.FinCases

/-!
December 24, page 118, lines 7032–7063. The arbitrary arm-statistic
form of the singleton-representative calculation from PR 47. The existing
utility theorem in PhysicalMarket remains unchanged.
-/

@[expose] public section
noncomputable section
namespace CQL.Prominence.Physical
variable {J : ℕ}

/-- Each physical available class has a unique representative, so every fixed
within-class implementation gives the original alternative's expected utility. -/
private theorem mean_single {K : WithinClassKernel (@classOf J)} {u : Alternative J → ℝ}
    {ψ : PhysicalMenu (Alternative J)} {s : Fin 3} {a : Alternative J}
    (rep : representatives classOf ψ s = {a}) : physicalMean K u ψ s = u a := by
  have hi := K.sum_one ψ s ((representatives_nonempty_iff _ _ _).mp (rep ▸ Finset.singleton_nonempty _))
  simp [physicalMean,rep,show K.weight ψ s a = 1 by simpa [rep] using hi]

theorem arm_values (K : WithinClassKernel (@classOf J)) (f : Alternative J → ℝ) (i : Fin J) :
    physicalMean K f (promoted i) 0 = f (.inl i) ∧
    physicalMean K f (promoted i) 2 = f (.inr 1) ∧
    physicalMean K f (competitive i) 0 = f (.inl i) ∧
    physicalMean K f (competitive i) 1 = f (.inr 0) ∧
    physicalMean K f (competitive i) 2 = f (.inr 1) := by
  have P₀ : representatives classOf (promoted i) 0 = {Sum.inl i} := by
    apply Finset.ext
    intro a
    rw [representatives,Finset.mem_filter]
    rcases a with j | j
    · simp [promoted,classOf]
    · fin_cases j <;> simp [promoted,classOf]
  have P₂ : representatives classOf (promoted i) 2 = {Sum.inr 1} := by
    apply Finset.ext
    intro a
    rw [representatives,Finset.mem_filter]
    rcases a with j | j
    · simp [promoted,classOf]
    · fin_cases j <;> simp [promoted,classOf]
  have C₀ : representatives classOf (competitive i) 0 = {Sum.inl i} := by
    apply Finset.ext
    intro a
    rw [representatives,Finset.mem_filter]
    rcases a with j | j
    · simp [competitive,classOf]
    · fin_cases j <;> simp [competitive,classOf]
  have C₁ : representatives classOf (competitive i) 1 = {Sum.inr 0} := by
    apply Finset.ext
    intro a
    rw [representatives,Finset.mem_filter]
    rcases a with j | j
    · simp [competitive,classOf]
    · fin_cases j <;> simp [competitive,classOf]
  have C₂ : representatives classOf (competitive i) 2 = {Sum.inr 1} := by
    apply Finset.ext
    intro a
    rw [representatives,Finset.mem_filter]
    rcases a with j | j
    · simp [competitive,classOf]
    · fin_cases j <;> simp [competitive,classOf]
  exact ⟨mean_single P₀,mean_single P₂,mean_single C₀,mean_single C₁,mean_single C₂⟩

end CQL.Prominence.Physical
