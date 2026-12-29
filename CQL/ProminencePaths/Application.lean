module

public import CQL.ProminencePaths.Calendar
public import CQL.ProminencePaths.Brand

/-!
# Costly prominence on the same consumer experiment

December 24 G.10. First take the actual calendar limit for each fixed
finite sensitivity and rule. Only then take the sensitivity limit.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace CQL.Prominence.Physical
open Probability

variable {J : ℕ} (M : Market J) (τ : Rule J) (K : WithinClassKernel (@classOf J))

/-- The equilibrium, learning process, menu and reward law are fixed before
considering any nonnegative charge. There is no cost term in the update. -/
theorem costly (β : Sensitivity) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : RewardLaws (Alternative J)}
    {X : Draws Ω (Alternative J) (Fin 3)} {κ : Prior (Fin 3)}
    {v₀ : Valuation (Fin 3)} {M₂ : ℝ} (hs : ObjectiveSampling (market M τ K) R X P β κ v₀)
    (hm : RewardMoments (market M τ K) R M₂) :
    (∃! z, IsSVE (market M τ K).reducedTree β z) ∧
    ConvergesTo (market M τ K) X P β κ v₀ (valuation M τ K β) ∧
    (∀ᵐ x ∂P, Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, offered (X.menu k x)) / n)
        atTop (𝓝 (frequency τ)) ∧ ∀ c : ℝ,
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, netFlow M c (X.menu k x) (X.arm k x)) / n)
        atTop (𝓝 (finiteNet M τ β c))) ∧
    ∀ c : ℝ, Tendsto (fun t => finiteNet M τ t c) atTop (𝓝 (netProfit M c τ)) :=
  ⟨⟨_,(sve_iff M τ K β _).mpr rfl,fun _ => (sve_iff M τ K β _).mp⟩,
    learning M τ K β hs hm,calendar M τ K β hs hm,evaluation M τ⟩

/-- An outcome comparison. This states the tie convention even when
the optimizing set is empty or has no least frequency. -/
def preferred (p q : ℝ × ℝ) : Prop :=
  q.1 < p.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

theorem tie_break (σ : Rule J) (c : ℝ) {p q : ℝ}
    (hp : Tendsto (fun t => finiteNet M τ t c) atTop (𝓝 p))
    (hq : Tendsto (fun t => finiteNet M σ t c) atTop (𝓝 q)) :
    preferred (p,frequency τ) (q,frequency σ) ↔
      netProfit M c σ < netProfit M c τ ∨
      (netProfit M c τ = netProfit M c σ ∧ frequency τ < frequency σ) := by
  rw [tendsto_nhds_unique hp (evaluation M τ c),tendsto_nhds_unique hq (evaluation M σ c)]
  rfl

theorem domain {c : ℝ} (hc : 0 ≤ c) :
    closure (range (limitSales M)) = feasibleSales M ∧
    IsGreatest (allocationNet M c '' feasibleSales M) (costValue M c) ∧
    ∀ d ∈ feasibleSales M, 0 < 1 - minSale M d ∧
      (surplus M M.competitor d < 0 → minimumFrequency M d = mean d) ∧
      (surplus M M.competitor d = 0 →
        minimumFrequency M d = (mean d - minSale M d)/(1 - minSale M d)) ∧
      minimumFrequency M d = sInf (sequenceFrequencyLimits M d) ∧
      ∃ σ : ℕ → Rule J, Tendsto (limitSales M ∘ σ) atTop (𝓝 d) ∧
        Tendsto (frequency ∘ σ) atTop (𝓝 (minimumFrequency M d)) := by
  refine ⟨closure_range_limitSales M,costValue_isGreatest M hc,?_⟩
  intro d hd
  refine ⟨sub_pos.mpr (minSale_lt_one M hd),?_,?_,least_frequency_eq_infimum M d hd,
    exists_least_frequency_sequence M d hd⟩
  · intro h
    exact ite_eq_left h
  · intro h
    exact ite_eq_right (not_lt.mpr h.ge)

end CQL.Prominence.Physical
