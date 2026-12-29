module

public import CQL.Bayesian.Experiment
import Mathlib.Tactic.Linarith

/-!
# Uniform deterministic estimates for the myopic values
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian
open Set Filter MeasureTheory
open scoped Topology

theorem harmonic_error {a v D E κ u : ℝ} (hk : 0 < κ) (hd : 0 ≤ D)
    (hi : |a - v| < u) (he : |E - v*D| ≤ u*D + u*κ) :
    |(κ*a + E)/(κ+D) - v| < 2*u := by
  have hp := add_pos_of_pos_of_nonneg hk hd
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  have hi' := mul_lt_mul_of_pos_left hi hk
  have hu : 0 < u := (abs_nonneg _).trans_lt hi
  rw [show κ*a + E - (κ+D)*v = κ*(a-v) + (E-v*D) by ring]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul,abs_of_pos hk]
  linarith only [hi',he,mul_nonneg hu.le hd]

variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y]

theorem deterministic_reward {q : Law Y} (h : ¬ diffuse q) (f : Y → ℝ)
    {j : Y} (hj : 0 < q.mass j) :
    f j = ∑ y, f y * q.mass y := by
  obtain ⟨i,hi,hu⟩ := Law.deterministic h
  rw [hu j hj,Finset.sum_eq_single i]
  · rw [hi,mul_one]
  · intro y _ hne
    have hz := le_antisymm (le_of_not_gt (fun hp => hne (hu y hp))) (q.nonneg _)
    rw [hz,mul_zero]
  · simp

namespace Model
variable {T : ReducedTree S} (D : Model T Y)
variable {σ : ChoiceProfile T.support} {a : S → Y → ℝ}

def amplitude := ∑ y, |D.reward y|

theorem amplitude_nonneg : 0 ≤ D.amplitude := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem initial_error (σ : ChoiceProfile T.support)
    {u : ℝ} (hu : 0 < u) (s : S)
    (h : ∀ y, |predictive a s y - (D.pool σ s).mass y| < u / (D.amplitude+1)) :
    |prediction D.reward a s - D.value σ s| < u := by
  let δ := u / (D.amplitude+1)
  have he : 0 < D.amplitude+1 := add_pos_of_nonneg_of_pos D.amplitude_nonneg one_pos
  have hd : 0 < δ := div_pos hu he
  rw [prediction,weighted,Finset.sum_div,value,beliefsValue,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt (lt_of_le_of_lt ?_
    (show D.amplitude * δ < u from ?_))
  · unfold amplitude
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [mul_div_assoc,← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (h y).le (abs_nonneg _)
  have ht : (D.amplitude + 1)*δ = u := mul_div_cancel₀ _ he.ne'
  linarith

theorem forecast_control [DecidableEq Y] (σ : ChoiceProfile T.support) {K u : ℝ} (hk : 0 < K) (hu : 0 < u) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ b P, PositiveShapes b → ProductPrior b P →
      concentrated P (D.pool σ) δ → ∀ s,
      |prediction D.reward b s - D.value σ s| < u ∧
        (diffuse (D.pool σ s) → K < shapeMass b s) := by
  have hd := div_pos hu (add_pos_of_nonneg_of_pos D.amplitude_nonneg one_pos)
  filter_upwards [prior_control (D.pool σ) hk hd] with δ hδ
  intro b P hb hP h s
  obtain ⟨he,hk'⟩ := hδ b P hb hP h s
  exact ⟨D.initial_error σ hu s he,hk'⟩

end Model
end CQL.Bayesian
