module

public import CQL.Bayesian.Posterior
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# A one-coordinate likelihood on a product prior

Restriction to a measurable rectangle commutes with the finite
product. After projecting on the selected class, the other factors
enter only through the masses of their respective sides.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian
open MeasureTheory Set Function
open scoped ENNReal

variable {S Y : Type*} [Fintype S] {j : Y} {c : ℝ}

theorem Tilt.density {ρ σ : Measure (Y → ℝ)} (h : Tilt j c ρ σ) :
    ρ.withDensity (fun x => ENNReal.ofReal (x j)) = ENNReal.ofReal c • σ := by
  ext s hs
  have he := h (s.indicator fun _ => 1) (measurable_const.indicator hs)
  have he' : (fun x : Y → ℝ => ENNReal.ofReal (x j) * s.indicator (fun _ => 1) x) =
      s.indicator (fun x => ENNReal.ofReal (x j)) := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [he',lintegral_indicator hs,lintegral_indicator hs,setLIntegral_one] at he
  rw [withDensity_apply _ hs,smul_apply,smul_eq_mul]
  exact he

variable {μ ν : S → Measure (Y → ℝ)} [∀ i, IsProbabilityMeasure (μ i)]
  [∀ i, IsProbabilityMeasure (ν i)] {i : S}

theorem product_rectangle [DecidableEq S] (μ : S → Measure (Y → ℝ))
    [∀ k, IsProbabilityMeasure (μ k)] (i : S) (j : Y) (s : S → Set (Y → ℝ)) :
    ∫⁻ q, ENNReal.ofReal (q i j) ∂(Measure.pi μ).restrict (Set.univ.pi s) =
      (∏ k ∈ Finset.univ.erase i, μ k (s k)) *
        ∫⁻ x, ENNReal.ofReal (x j) ∂(μ i).restrict (s i) := by
  rw [Measure.restrict_pi_pi]
  have hw : Measurable (fun x : Y → ℝ => ENNReal.ofReal (x j)) :=
    (measurable_pi_apply j).ennreal_ofReal
  have h := lintegral_map (μ := Measure.pi fun k => (μ k).restrict (s k))
    hw (measurable_pi_apply i)
  rw [Measure.pi_map_eval,lintegral_smul_measure] at h
  simp only [Measure.restrict_apply_univ,smul_eq_mul] at h
  exact h.symm

theorem product_density (hc : 0 < c) (h : Tilt j c (μ i) (ν i))
    (he : ∀ k, k ≠ i → μ k = ν k) :
    (Measure.pi μ).withDensity (fun q => ENNReal.ofReal (q i j)) =
      ENNReal.ofReal c • Measure.pi ν := by
  classical
  let w := fun q : S → Y → ℝ => ENNReal.ofReal (q i j)
  let k := ENNReal.ofReal c
  have hk : k ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have ht : k ≠ ∞ := ENNReal.ofReal_ne_top
  have hh : Measure.pi ν = k⁻¹ • (Measure.pi μ).withDensity w := by
    apply Measure.pi_eq
    intro s hs
    have hm : ∫⁻ x, ENNReal.ofReal (x j) ∂(μ i).restrict (s i) = k * ν i (s i) := by
      rw [← withDensity_apply _ (hs i),h.density,smul_apply,smul_eq_mul]
    have hp : (∏ l ∈ Finset.univ.erase i, μ l (s l)) =
        ∏ l ∈ Finset.univ.erase i, ν l (s l) :=
      Finset.prod_congr rfl fun l hl => by rw [he l (Finset.ne_of_mem_erase hl)]
    rw [smul_apply,smul_eq_mul,withDensity_apply w (MeasurableSet.univ_pi hs)]
    unfold w
    rw [product_rectangle μ i j s,hm,hp,mul_left_comm _ k,← mul_assoc,
      ENNReal.inv_mul_cancel hk ht,one_mul,Finset.prod_erase_mul _ _ (Finset.mem_univ _)]
  rw [hh,smul_smul,ENNReal.mul_inv_cancel hk ht,one_smul]

theorem product_tilt (hc : 0 < c) (h : Tilt j c (μ i) (ν i))
    (he : ∀ k, k ≠ i → μ k = ν k)
    {f : (S → Y → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, ENNReal.ofReal (q i j) * f q ∂Measure.pi μ =
      ENNReal.ofReal c * ∫⁻ q, f q ∂Measure.pi ν := by
  have hw : Measurable (fun q : S → Y → ℝ => ENNReal.ofReal (q i j)) :=
    ((measurable_pi_apply j).comp (measurable_pi_apply i)).ennreal_ofReal
  have ht := lintegral_withDensity_eq_lintegral_mul (Measure.pi μ) hw hf
  rw [product_density hc h he,lintegral_smul_measure] at ht
  exact ht.symm

end CQL.Bayesian
