module

public import CQL.Prominence.Market
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Joint masses of states and menus

Appendix G, (G.2) and (G.5), lines 4365–4382 and 4457–4472,
PDF pp. 104–106. The conditional state mixture on a row is preserved
when conditioning also on a brand purchase at positive probability.
-/

@[expose] public section
noncomputable section

namespace CQL.Prominence
variable {J : ℕ}

def promotedStateMass (τ : Rule J) (i : Fin J) : ℝ := (τ i : ℝ) / J
def competitiveStateMass (τ : Rule J) (i : Fin J) : ℝ := (1 - (τ i : ℝ)) / J

theorem stateMass_sum (τ : Rule J) (i : Fin J) :
    promotedStateMass τ i + competitiveStateMass τ i = 1/(J : ℝ) := by
  simp [promotedStateMass, competitiveStateMass, ← add_div]

theorem promotedStateMass_sum (τ : Rule J) : ∑ i, promotedStateMass τ i = frequency τ := by
  simp [promotedStateMass, frequency, mean, Finset.sum_div]

theorem competitiveStateMass_sum (M : Market J) (τ : Rule J) :
    ∑ i, competitiveStateMass τ i = 1-frequency τ := by
  rw [← mean_complement M τ]
  simp only [competitiveStateMass, mean, Finset.sum_div]

theorem promotedStateMass_reward (M : Market J) (τ : Rule J) :
    ∑ i, promotedStateMass τ i * M.product i = promotedMass M τ := by
  unfold promotedStateMass promotedMass mean
  simp only [div_mul_eq_mul_div, Finset.sum_div]

theorem competitiveStateMass_reward (M : Market J) (τ : Rule J) :
    ∑ i, competitiveStateMass τ i * M.product i = mean M.product - promotedMass M τ := by
  rw [← mean_product_complement M τ]
  unfold competitiveStateMass mean
  simp only [div_mul_eq_mul_div, Finset.sum_div]

theorem state_brand_mass (τ : Rule J) (A B : ℝ) (i : Fin J) :
    promotedStateMass τ i * A + competitiveStateMass τ i * B = sales τ A B i / J := by
  simp [promotedStateMass, competitiveStateMass, sales, div_mul_eq_mul_div, add_div]

theorem promoted_conditional_state (τ : Rule J) (hT : 0 < frequency τ) {A : ℝ}
    (hA : 0 < A) (i : Fin J) :
    0 < frequency τ * A ∧ promotedStateMass τ i * A / (frequency τ * A) = (τ i : ℝ) / ((J : ℝ) * frequency τ) := by
  refine ⟨mul_pos hT hA, ?_⟩
  rw [mul_div_mul_right _ _ hA.ne', promotedStateMass, div_div]

theorem competitive_conditional_state (τ : Rule J) (hT : frequency τ < 1) {B : ℝ}
    (hB : 0 < B) (i : Fin J) :
    0 < (1-frequency τ) * B ∧ competitiveStateMass τ i * B / ((1-frequency τ) * B) =
      (1-(τ i : ℝ)) / ((J : ℝ) * (1-frequency τ)) := by
  refine ⟨mul_pos (sub_pos.mpr hT) hB, ?_⟩
  rw [mul_div_mul_right _ _ hB.ne', competitiveStateMass, div_div]

end CQL.Prominence
