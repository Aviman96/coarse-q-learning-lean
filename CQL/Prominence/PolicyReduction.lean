module

public import CQL.Prominence.PolicyMoments
public import CQL.Prominence.PolicyFibers

/-! The three quantified replacements in G.12, PDF pp. 122–124. -/

@[expose] public section
noncomputable section
open Set

namespace CQL.Prominence

variable {J : ℕ}

theorem two_moment_selection (M : Market J) (τ : Rule J) (c : (Fin J → ℝ) →ₗ[ℝ] ℝ) :
    ∃ z : Rule J, frequency z = frequency τ ∧ promotedMass M z = promotedMass M τ ∧
      fractionalCount z ≤ 2 ∧ c (ruleVector τ) ≤ c (ruleVector z) := by
  let rows : Fin 2 → (Fin J → ℝ) →ₗ[ℝ] ℝ := ![weightedPolicy 1, weightedPolicy M.product]
  obtain ⟨z,he,hs,hm,_⟩ := sparse_moment_rule rows c 0 τ
  refine ⟨z,?_,?_,hs,hm τ (fun _ => rfl)⟩
  · simpa [rows,weightedPolicy_one] using he 0
  · simpa [rows,weightedPolicy_product] using he 1

theorem two_state_improvement {M : Market J} {v : BranchFamily J} (hv : IsFamily M v)
    (share : ℝ) (e : Evaluation) (τ : Rule J) : ∃ z : Rule J,
    fractionalCount z ≤ 2 ∧ Preserved M v τ z ∧ populationProfit M v share e τ ≤ populationProfit M v share e z := by
  let r := coarseRates M v τ e
  obtain ⟨z,hT,hU,hs,hm⟩ := two_moment_selection M τ (profitSlope M share e r.promoted r.competitive)
  exact ⟨z,hs,preserved_of_moments hv hT hU, by
    rw [populationProfit_affine M v τ, populationProfit_affine M v z, rates_of_moments hv hT hU]
    exact add_le_add hm le_rfl⟩

private theorem all_coarse_slope (M : Market J) (e : Evaluation) (A B : ℝ) (z : Rule J) :
    profitSlope M 1 e A B (ruleVector z) = weightedPolicy M.margin (ruleVector z) * (A-B) := by
  change mean (fun i => _ * (ruleVector z i)) = mean _ * _
  rw [← mean_mul_const]
  congr 1
  funext i
  ring

theorem all_coarse_simultaneous {M : Market J} {v : BranchFamily J} (hv : IsFamily M v)
    (τ : Rule J) : ∃ z : Rule J, fractionalCount z ≤ 2 ∧ Preserved M v τ z ∧
      ∀ e, populationProfit M v 1 e τ ≤ populationProfit M v 1 e z := by
  obtain ⟨z,hT,hU,hs,hm⟩ := two_moment_selection M τ (weightedPolicy M.margin)
  refine ⟨z,hs,preserved_of_moments hv hT hU,fun e => ?_⟩
  rw [populationProfit_affine M v τ, populationProfit_affine M v z, rates_of_moments hv hT hU,
    all_coarse_slope,all_coarse_slope]
  exact add_le_add (mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (coarse_competitive_le_promoted hv τ e))) le_rfl

end CQL.Prominence
