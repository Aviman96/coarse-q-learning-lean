module

public import CQL.Welfare.ObjectiveExample
public import CQL.Welfare.RankingOracle
import Mathlib.Tactic.Ring

/-! # The informed alternative bound with menu-dependent means -/

@[expose] public section
noncomputable section
namespace CQL.RankingClocks
open Set

variable {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    (D : ObjectiveModel A S) (μ : PhysicalMenu A → A → ℝ)

def full : ℝ := ∑ ψ, D.mass ψ * ψ.val.sup' ψ.property (μ ψ)

def reduced : ReducedTree D.ActiveClass where
  support := D.reducedSupport
  parameters := { D.reducedTree.parameters with
    payoff := fun i =>
      (∑ ψ ∈ D.fiber i.1.val,
        D.mass ψ * physicalMean D.implementation (μ ψ) ψ i.2.val.val) / D.fiberMass i.1.val }

omit [Fintype S] in
theorem physical_bound (ψ : PhysicalMenu A) (s : S) (hs : s ∈ ψ.val.image D.classOf) :
    physicalMean D.implementation (μ ψ) ψ s ≤ ψ.val.sup' ψ.property (μ ψ) := by
  let K := D.implementation
  calc
    _ ≤ ∑ a ∈ representatives D.classOf ψ s, K.weight ψ s a * ψ.val.sup' ψ.property (μ ψ) :=
      Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
        (Finset.le_sup' _ (Finset.mem_filter.mp ha).1) (K.nonneg ψ s a)
    _ = _ := by rw [← Finset.sum_mul,K.sum_one ψ s hs,one_mul]

theorem class_bound (m : Menu D.reducedSupport) (s : D.ActiveClass) (hs : s ∈ m.val) :
    D.fiberMass m.val * payoff0 (reduced D μ) m.val s ≤
      ∑ ψ ∈ D.fiber m.val, D.mass ψ * ψ.val.sup' ψ.property (μ ψ) := by
  rw [payoff0_of_mem (reduced D μ) m.property hs]
  change D.fiberMass m.val * ((∑ ψ ∈ D.fiber m.val, D.mass ψ *
    physicalMean D.implementation (μ ψ) ψ s.val) / D.fiberMass m.val) ≤ _
  rw [mul_div_cancel₀ _ ((D.mem_reducedSupport _).mp m.property).ne']
  apply Finset.sum_le_sum
  intro ψ hψ
  refine mul_le_mul_of_nonneg_left (physical_bound D μ ψ s.val ?_) (D.mass_nonneg _)
  rw [← D.mem_classMenu,(D.mem_fiber m.val ψ).mp hψ]
  exact hs

theorem informed_bound : menuWelfare (reduced D μ) ≤ full D μ := by
  unfold full menuWelfare
  rw [← D.sum_supported_fibers (fun ψ => D.mass ψ * ψ.val.sup' ψ.property (μ ψ))
    (fun ψ hz => by rw [hz,zero_mul])]
  apply Finset.sum_le_sum
  intro m _
  obtain ⟨s,hs,he⟩ := Finset.exists_mem_eq_sup' (D.reducedSupport.menu_ne m.val m.property)
    (payoff0 (reduced D μ) m.val)
  rw [menuMax,he]
  exact class_bound D μ m s hs

theorem fixed_means : menuWelfare D.reducedTree ≤ D.fullWelfare :=
  informed_bound D (fun _ => D.mean)

end CQL.RankingClocks
