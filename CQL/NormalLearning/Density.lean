module

public import CQL.NormalLearning.Joint
public import Mathlib.Basic.ENNReal.BigOperators

/-!
# Identifying a finite product density as a probability law

First test all measurable rectangles. This avoids conditioning on a
probability-zero event under the subjective Gaussian model.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace CQL.NormalLearning

variable {S : Type*} [Fintype S]

theorem rectangle (f : S → ℝ → ℝ) (B : S → Set ℝ) (hB : ∀ s, MeasurableSet (B s)) :
    (∫ u : S → ℝ in univ.pi B, ∏ s, f s (u s)) =
      ∏ s, ∫ t in B s, f s t := by
  classical
  have he : (univ.pi B).indicator (fun u => ∏ s, f s (u s)) =
      fun u => ∏ s, (B s).indicator (f s) (u s) := by
    funext u
    by_cases h : u ∈ univ.pi B
    · rw [indicator_of_mem h]
      exact Finset.prod_congr rfl fun s _ => (indicator_of_mem (h s (mem_univ s)) _).symm
    · rw [indicator_of_notMem h]
      obtain ⟨s,hs⟩ : ∃ s, u s ∉ B s := by
        by_contra! h'
        exact h fun s _ => h' s
      exact (Finset.prod_eq_zero (Finset.mem_univ s) (indicator_of_notMem hs (f s))).symm
  rw [← integral_indicator (MeasurableSet.univ_pi hB),he,
    integral_fintype_prod_volume_eq_prod (E := fun _ : S => ℝ)
      (fun s => (B s).indicator (f s))]
  exact Finset.prod_congr rfl fun s _ => integral_indicator (hB s)

variable [DecidableEq S]
  (v : Noise S) (κ : Prior S) (v₀ : Valuation S) (c : ℕ → S) (r : ℕ → ℝ)

def marginal (v : Noise S) (κ : Prior S) (v₀ : Valuation S)
    (c : ℕ → S) (r : ℕ → ℝ) (k : ℕ) (s : S) : Measure ℝ :=
  gaussianReal (learningValuation κ v₀ c r k s) (varianceAt v κ c k s)

theorem product_density (k : ℕ) :
    Measure.pi (marginal v κ v₀ c r k) =
      volume.withDensity (fun u => ENNReal.ofReal (joint v κ v₀ c r k u)) := by
  let : ∀ s, IsProbabilityMeasure (marginal v κ v₀ c r k s) := by
    intro s
    unfold marginal
    infer_instance
  refine Measure.pi_eq fun B hB => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hB),
    ← ofReal_integral_eq_lintegral_ofReal (joint_integrable v κ v₀ c r k).restrict
      (ae_of_all _ fun u => (joint_pos v κ v₀ c r k u).le)]
  unfold joint
  rw [rectangle _ _ hB,ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun s _ => ?_
    exact (gaussianReal_apply_eq_integral _ (variance_pos v κ c k s).ne' (B s)).symm
  · intro s _
    exact integral_nonneg (fun x => (kernel_pos v κ v₀ c r k s x).le)

end CQL.NormalLearning
