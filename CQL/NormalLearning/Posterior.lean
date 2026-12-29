module

public import CQL.NormalLearning.Density

/-!
# The pointwise posterior law for all class means

Arbitrary histories enter through the likelihood. The product form of
the posterior and the individual normal laws are conclusions.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace CQL.NormalLearning

variable {S : Type*} [Fintype S] [DecidableEq S]
  (v : Noise S) (κ : Prior S) (v₀ : Valuation S) (c : ℕ → S) (r : ℕ → ℝ)

def posterior (v : Noise S) (κ : Prior S) (v₀ : Valuation S)
    (c : ℕ → S) (r : ℕ → ℝ) (k : ℕ) : Measure (S → ℝ) :=
  let L := raw v κ v₀ c r k
  volume.withDensity (fun u => ENNReal.ofReal (L u / (∫ z, L z)))

theorem bayes (k : ℕ) {d : ℝ} (hd : 0 < d) :
    let L := fun u => d * raw v κ v₀ c r k u
    0 < (∫ z, L z) ∧
    volume.withDensity (fun u => ENNReal.ofReal (L u / (∫ z, L z))) =
      Measure.pi (marginal v κ v₀ c r k) := by
  obtain ⟨_,_,hi,he⟩ := pointwise v κ v₀ c r k hd
  refine ⟨hi,?_⟩
  rw [product_density]
  exact withDensity_congr_ae (ae_of_all _ fun u => congrArg ENNReal.ofReal (he u))

theorem posterior_product (k : ℕ) :
    posterior v κ v₀ c r k = Measure.pi (marginal v κ v₀ c r k) := by
  simpa only [one_mul,posterior] using (bayes v κ v₀ c r k one_pos).2

theorem posterior_probability (k : ℕ) :
    IsProbabilityMeasure (posterior v κ v₀ c r k) := by
  rw [posterior_product]
  unfold marginal
  infer_instance

theorem prior_product :
    posterior v κ v₀ c r 0 = Measure.pi (fun s =>
      gaussianReal (v₀ s) (v.val s / ⟨κ.val s,(κ.property s).le⟩)) := by
  rw [posterior_product]
  apply congrArg Measure.pi
  funext s
  have he : weight κ c 0 s = ⟨κ.val s,(κ.property s).le⟩ := by
    apply NNReal.eq
    simp [weight]
  rw [marginal,varianceAt,he,learningValuation_zero]

def belief (v : Noise S) (κ : Prior S) (v₀ : Valuation S)
    (c : ℕ → S) (r : ℕ → ℝ) (k : ℕ) (s : S) : Measure ℝ :=
  (posterior v κ v₀ c r k).map (Function.eval s)

theorem belief_eq (k : ℕ) (s : S) :
    belief v κ v₀ c r k s =
      gaussianReal (learningValuation κ v₀ c r k s) (varianceAt v κ c k s) := by
  rw [belief,posterior_product]
  let : ∀ i, IsProbabilityMeasure (marginal v κ v₀ c r k i) := by
    intro i
    unfold marginal
    infer_instance
  exact (measurePreserving_eval (marginal v κ v₀ c r k) s).map_eq

end CQL.NormalLearning
