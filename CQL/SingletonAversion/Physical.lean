module

public import CQL.Core.ObjectiveReduction
public import CQL.Dynamics.GroupSelection

/-!
# Common payoff components on physical menus

December 24, §5.2, lines 1834–1849, and the menu-dependent means in
lines 309–329. The objective model supplies the menu law, class map and
implementation kernel. The input mean table may vary with the menu.
-/

@[expose] public section
noncomputable section
namespace CQL.SingletonAversion
open HighSingleton

variable {A S : Type*} [DecidableEq A] [DecidableEq S]

def addCommon (μ : PhysicalMenu A → A → ℝ) (ξ : PhysicalMenu A → ℝ)
    (ψ : PhysicalMenu A) (a : A) : ℝ := μ ψ a + ξ ψ

theorem alternative_difference (μ : PhysicalMenu A → A → ℝ) (ξ : PhysicalMenu A → ℝ)
    (ψ : PhysicalMenu A) (a b : A) :
    addCommon μ ξ ψ a - addCommon μ ξ ψ b = μ ψ a - μ ψ b :=
  add_sub_add_right_eq_sub _ _ _

/-- Only the weights on the representatives of the chosen class contribute. -/
theorem physical_mean {ρ : A → S} (K : WithinClassKernel ρ) (μ : PhysicalMenu A → A → ℝ)
    (ξ : PhysicalMenu A → ℝ) (ψ : PhysicalMenu A) (s : S) (hs : s ∈ ψ.val.image ρ) :
    physicalMean K (addCommon μ ξ ψ) ψ s = physicalMean K (μ ψ) ψ s + ξ ψ := by
  simp only [physicalMean, addCommon, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    K.sum_one ψ s hs, one_mul]

theorem class_difference {ρ : A → S} (K : WithinClassKernel ρ) (μ : PhysicalMenu A → A → ℝ)
    (ξ : PhysicalMenu A → ℝ) (ψ : PhysicalMenu A) (s t : S)
    (hs : s ∈ ψ.val.image ρ) (ht : t ∈ ψ.val.image ρ) :
    physicalMean K (addCommon μ ξ ψ) ψ s - physicalMean K (addCommon μ ξ ψ) ψ t =
      physicalMean K (μ ψ) ψ s - physicalMean K (μ ψ) ψ t := by
  rw [physical_mean K μ ξ ψ s hs, physical_mean K μ ξ ψ t ht, add_sub_add_right_eq_sub]

variable [Fintype A] [Fintype S] (D : ObjectiveModel A S)

/-- The same supported incidences and menu probabilities as in the core reduction. -/
def tree (μ : PhysicalMenu A → A → ℝ) : ReducedTree D.ActiveClass :=
  withPayoffs D.reducedTree fun i =>
    (∑ ψ ∈ D.fiber i.1.val,
      D.mass ψ * physicalMean D.implementation (μ ψ) ψ i.2.val.val) / D.fiberMass i.1.val

theorem stationary : tree D (fun _ => D.mean) = D.reducedTree := rfl

/-- The active-label fiber can include zero-mass menus with additional inactive labels. -/
def fiberMean (ξ : PhysicalMenu A → ℝ) (ω : Menu D.reducedSupport) : ℝ :=
  (∑ ψ ∈ D.fiber ω.val, D.mass ψ * ξ ψ) / D.fiberMass ω.val

theorem fiber_mean_original (ξ : PhysicalMenu A → ℝ) (ω : Menu D.reducedSupport) :
    fiberMean D ξ ω =
      ∑ ψ : PhysicalMenu A with ψ.val.image D.classOf = D.originalMenu ω.val,
        D.mass ψ / D.fiberMass ω.val * ξ ψ := by
  rw [fiberMean, D.sum_fiber_eq_original, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => (div_mul_eq_mul_div ..).symm

variable (μ : PhysicalMenu A → A → ℝ) (ξ : PhysicalMenu A → ℝ)

/-- The reduced change is constant across the available classes in a row. -/
theorem incidence_change (i : Incidence D.reducedSupport) :
    (tree D (addCommon μ ξ)).parameters.payoff i =
      (tree D μ).parameters.payoff i + fiberMean D ξ i.1 := by
  unfold tree withPayoffs fiberMean
  dsimp only
  rw [← add_div, ← Finset.sum_add_distrib]
  refine congrArg (· / D.fiberMass i.1.val) (Finset.sum_congr rfl fun ψ hψ => ?_)
  have hs : i.2.val.val ∈ ψ.val.image D.classOf := by
    apply (D.mem_classMenu ψ i.2.val).mp
    rw [(D.mem_fiber _ ψ).mp hψ]
    exact i.2.property
  rw [physical_mean D.implementation μ ξ ψ _ hs, mul_add]

theorem payoff_change (ω : Menu D.reducedSupport) (s : D.ActiveClass) (hs : s ∈ ω.val) :
    payoff0 (tree D (addCommon μ ξ)) ω.val s = payoff0 (tree D μ) ω.val s + fiberMean D ξ ω := by
  rw [payoff0_of_mem _ ω.property hs, payoff0_of_mem _ ω.property hs]
  exact incidence_change D μ ξ ⟨ω, ⟨s, hs⟩⟩

theorem reduced_difference (ω : Menu D.reducedSupport) (s t : D.ActiveClass)
    (hs : s ∈ ω.val) (ht : t ∈ ω.val) :
    payoff0 (tree D (addCommon μ ξ)) ω.val s - payoff0 (tree D (addCommon μ ξ)) ω.val t =
      payoff0 (tree D μ) ω.val s - payoff0 (tree D μ) ω.val t := by
  rw [payoff_change D μ ξ ω s hs, payoff_change D μ ξ ω t ht, add_sub_add_right_eq_sub]

end CQL.SingletonAversion
