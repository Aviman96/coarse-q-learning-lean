module

public import CQL.TransverseEscape.MomentData
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Passing conditional moment bounds to almost sure limits

December 24, Appendix A, physical p. 59, lines 2627–2652.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace CQL.TransverseEscape

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E]
variable {P : Measure Ω} {F : Filtration ℕ mΩ} {n k j : ℕ} {D : ℕ → Ω → E} {K : ℝ}

namespace MomentProof

variable {m : MeasurableSpace Ω}

theorem one_norm_eq_integral {f : Ω → ℝ} (hi : Integrable f P) (h0 : ∀ x, 0 ≤ f x) :
    eLpNorm f 1 P = ENNReal.ofReal (∫ x, f x ∂P) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi]
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]

/-- Fatou's lemma for nonnegative real functions, including integrability of
the limit. The `eLpNorm` inequality is applied at exponent one. -/
theorem fatou_nonneg {Y : ℕ → Ω → ℝ} {M : Ω → ℝ} {a : ℝ}
    (hi : ∀ j, Integrable (Y j) P) (hy : ∀ j x, 0 ≤ Y j x) (hM : ∀ x, 0 ≤ M x)
    (ht : ∀ᵐ x ∂P, Tendsto (fun j => Y j x) atTop (𝓝 (M x)))
    (hb : ∀ j, (∫ x, Y j x ∂P) ≤ a) : Integrable M P ∧ (∫ x, M x ∂P) ≤ a := by
  have hm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun j => (hi j).aestronglyMeasurable) ht
  have h1 : eLpNorm M 1 P ≤ ENNReal.ofReal a := by
    refine Lp.eLpNorm_le_of_ae_tendsto (.of_forall fun j => ?_)
      (fun j => (hi j).aestronglyMeasurable) hm ht
    rw [one_norm_eq_integral (hi j) (hy j)]
    exact ENNReal.ofReal_le_ofReal (hb j)
  have hmi : Integrable M P :=
    memLp_one_iff_integrable.mp (h1.trans_lt ENNReal.ofReal_lt_top)
  rw [one_norm_eq_integral hmi hM] at h1
  exact ⟨hmi, (ENNReal.ofReal_le_ofReal_iff ((integral_nonneg (hy 0)).trans (hb 0))).mp h1⟩

variable [IsProbabilityMeasure P]

/-- Test the inequality on each event in the conditioning σ-algebra, with
its actual probability as a factor. No regular conditional law is needed. -/
theorem conditional_fatou (hm : m ≤ mΩ) {Y : ℕ → Ω → ℝ} {M : Ω → ℝ} {a : ℝ}
    (hi : ∀ j, Integrable (Y j) P) (hy : ∀ j x, 0 ≤ Y j x) (hM : ∀ x, 0 ≤ M x)
    (ht : ∀ᵐ x ∂P, Tendsto (fun j => Y j x) atTop (𝓝 (M x)))
    (hb : ∀ j, ∀ᵐ x ∂P, P[Y j | m] x ≤ a) :
    Integrable M P ∧ ∀ᵐ x ∂P, P[M | m] x ≤ a := by
  have hs (H : Set Ω) (hH : MeasurableSet[m] H) :
      IntegrableOn M H P ∧ (∫ x in H, M x ∂P) ≤ P.real H * a := by
    refine fatou_nonneg (mΩ := mΩ) (P := P.restrict H)
      (fun j => (hi j).integrableOn) hy hM (ae_restrict_of_ae ht) ?_
    intro j
    rw [← setIntegral_condExp hm (hi j) hH]
    exact (setIntegral_mono_ae integrable_condExp.integrableOn
      (integrable_const a).integrableOn (hb j)).trans_eq (setIntegral_const a)
  have hmi := integrableOn_univ.mp (hs Set.univ MeasurableSet.univ).1
  refine ⟨hmi, ?_⟩
  change P[M | m] ≤ᵐ[P] fun _ => a
  apply ae_le_of_ae_le_trim (hm := hm)
  refine ae_le_of_forall_setIntegral_le
    (integrable_condExp.trim hm stronglyMeasurable_condExp) (integrable_const a) ?_
  intro H hH _
  rw [← setIntegral_trim hm stronglyMeasurable_condExp hH,
    ← setIntegral_trim hm stronglyMeasurable_const hH,
    setIntegral_condExp hm hmi hH, setIntegral_const]
  exact (hs H hH).2

/-- Almost sure convergence and a uniform conditional bound on a positive
integer moment imply the same conditional bound for the limit. -/
theorem conditional_power (hm : m ≤ mΩ) {Y : ℕ → Ω → E} {M : Ω → E} {a : ℝ}
    {p : ℕ} (hp : p ≠ 0) (hi : ∀ j, MemLp (Y j) p P)
    (ht : ∀ᵐ x ∂P, Tendsto (fun j => Y j x) atTop (𝓝 (M x)))
    (hb : ∀ j, ∀ᵐ x ∂P, P[fun y => ‖Y j y‖ ^ p | m] x ≤ a) :
    MemLp M p P ∧ ∀ᵐ x ∂P, P[fun y => ‖M y‖ ^ p | m] x ≤ a := by
  have hm' := aestronglyMeasurable_of_tendsto_ae atTop
    (fun j => (hi j).aestronglyMeasurable) ht
  have ht' : ∀ᵐ x ∂P, Tendsto (fun j => ‖Y j x‖ ^ p) atTop (𝓝 (‖M x‖ ^ p)) := by
    filter_upwards [ht] with x hx using hx.norm.pow p
  obtain ⟨hi', he⟩ := conditional_fatou (mΩ := mΩ) hm
    (fun j => (hi j).integrable_norm_pow hp)
    (fun _ _ => by positivity) (fun _ => by positivity) ht' hb
  refine ⟨(integrable_norm_rpow_iff hm' (by exact_mod_cast hp) (by simp)).mp ?_, he⟩
  simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using hi'

/-- On a probability space the conditional second moment also bounds the
unconditional L² norm. -/
theorem lp_two_bound (hm : m ≤ mΩ) {f : Ω → E} {a : ℝ}
    (hi : MemLp f 2 P) (hb : ∀ᵐ x ∂P, P[fun y => ‖f y‖ ^ 2 | m] x ≤ a) :
    eLpNorm f 2 P ≤ ENNReal.ofReal (Real.sqrt a) := by
  have hu : (∫ x, ‖f x‖ ^ 2 ∂P) ≤ a := by
    rw [← integral_condExp hm]
    refine (integral_mono_ae integrable_condExp (integrable_const a) hb).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  rw [hi.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp_rw [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hu)

end MomentProof

end CQL.TransverseEscape
