module

public import CQL.NormalLearning.Adaptive

/-!
# Updating the independent prior measure

December §5.1, lines 1742–1769. The normalized joint density agrees
pointwise in the history with reweighting the product prior by the
selected rewards' likelihood. As a function of realized draws, the
resulting probability law is measurable for the observed filtration.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace CQL.NormalLearning
open Probability

variable {S : Type*} [Fintype S] [DecidableEq S]
  (v : Noise S) (κ : Prior S) (v₀ : Valuation S) (c : ℕ → S) (r : ℕ → ℝ)

def priorLaw (v : Noise S) (κ : Prior S) (v₀ : Valuation S) : Measure (S → ℝ) :=
  Measure.pi (fun s => gaussianReal (v₀ s) (v.val s / ⟨κ.val s,(κ.property s).le⟩))

def likelihood (v : Noise S) (c : ℕ → S) (r : ℕ → ℝ) (k : ℕ) (u : S → ℝ) : ℝ :=
  ∏ j ∈ Finset.range k, gaussianPDFReal (u (c j)) (v.val (c j)) (r j)

theorem bayes_from_prior (k : ℕ) :
    let π := priorLaw v κ v₀
    let L := likelihood v c r k
    Integrable L π ∧ 0 < (∫ u, L u ∂π) ∧
      π.withDensity (fun u => ENNReal.ofReal (L u / (∫ z, L z ∂π))) =
        posterior v κ v₀ c r k := by
  intro π L
  let f (u : S → ℝ) := ∏ s, priorDensity v κ v₀ s (u s)
  have hf : Measurable f := Finset.measurable_fun_prod _ fun s _ =>
    (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply (X := fun _ : S => ℝ) s)
  have hp (u) : 0 < f u := by
    simpa only [f, joint, initial] using joint_pos v κ v₀ c r 0 u
  have hL : Measurable L := by
    refine Finset.measurable_fun_prod _ fun j _ => ?_
    exact measurable_uncurry_gaussianPDFReal.comp
      ((measurable_pi_apply (X := fun _ : S => ℝ) (c j)).prodMk
        (measurable_const (a := (v.val (c j),r j))))
  have hπ : π = volume.withDensity (fun u => ENNReal.ofReal (f u)) := by
    calc
      π = posterior v κ v₀ c r 0 := (prior_product v κ v₀ c r).symm
      _ = _ := by rw [posterior_product, product_density]; simp only [joint, initial, f]
  have he : (∫ u, L u ∂π) = ∫ u, raw v κ v₀ c r k u := by
    rw [hπ, integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hp u).le]
    rfl
  have hz : 0 < (∫ u, L u ∂π) := by
    rw [he]
    simpa only [one_mul] using (pointwise v κ v₀ c r k one_pos).2.2.1
  refine ⟨Integrable.of_integral_ne_zero hz.ne',hz,?_⟩
  let Z := ∫ u, L u ∂π
  have hm : Measurable (fun u => ENNReal.ofReal (L u / Z)) :=
    (hL.div_const _).ennreal_ofReal
  change π.withDensity (fun u => ENNReal.ofReal (L u / Z)) = _
  conv_lhs => lhs; rw [hπ]
  rw [← withDensity_mul _ hf.ennreal_ofReal hm]
  refine withDensity_congr_ae (ae_of_all _ fun u => ?_)
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hp u).le, ← mul_div_assoc]
  dsimp only [Z]
  rw [he]
  rfl

variable {Ω : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Joint measurability uses only the class menus, choices and observed
rewards strictly before the current date. -/
theorem measurable_posterior (Y : ℕ → Ω → Observation S) (k : ℕ) :
    Measurable[historyInfo Y k] (fun x =>
      posterior v κ v₀ (fun j => (Y j x).2.1) (fun j => (Y j x).2.2) k) := by
  let : MeasurableSpace Ω := historyInfo Y k
  let C := fun (x : Ω) j => (Y j x).2.1
  let R := fun (x : Ω) j => (Y j x).2.2
  have hm : Measurable (fun x => learningValuation κ v₀ (C x) (R x) k) := by
    have hh := (measurable_valueAtHistory κ v₀ k).comp (comap_measurable (past Y k))
    simpa only [Function.comp_def, valueAtHistory_past, C, R] using hh
  have hv (s : S) : Measurable (fun x => varianceAt v κ (C x) k s) := by
    let w (n : ℕ) : ℝ≥0 := ⟨κ.val s + n,
      add_nonneg (κ.property s).le (Nat.cast_nonneg _)⟩
    let g (n : ℕ) := v.val s / w n
    exact (measurable_of_countable (f := g)).comp
      (measurable_visitsBefore_of_past (fun j x => (Y j x).2.1) s k fun j hj =>
        (historyInfo_eval Y hj).snd.fst)
  simp_rw [posterior_product, product_density]
  apply measurable_withDensity
  unfold Function.uncurry joint
  refine Measurable.ennreal_ofReal (Finset.measurable_fun_prod _ fun s _ => ?_)
  exact measurable_uncurry_gaussianPDFReal.comp
    ((((measurable_pi_apply (X := fun _ : S => ℝ) s).comp hm).comp measurable_fst).prodMk
      (((hv s).comp measurable_fst).prodMk
        ((measurable_pi_apply (X := fun _ : S => ℝ) s).comp measurable_snd)))

end CQL.NormalLearning
