module

public import CQL.TransverseEscape.Stopped
public import CQL.TransverseEscape.Truncation

/-!
# Conditional comparison for an infinite sum of norms

December 24, Appendix A, lines 2616–2625.
The deterministic bounds are summable. First obtain absolute convergence
almost surely and integrability of the full series. This justifies
interchanging the sum and the conditional expectation on the initial
history. The argument does not require a regular conditional probability.
-/

@[expose] public section
noncomputable section
namespace CQL.TransverseEscape
open MeasureTheory Filter Set
open scoped Topology
open scoped ENNReal

namespace Remainder

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]

theorem conditional_series {f : ℕ → Ω → ℝ} {u : ℕ → ℝ} {c : ℝ}
    (hm : m ≤ mΩ) (hf : ∀ k, Integrable (f k) P) (hp : ∀ k x, 0 ≤ f k x)
    (hb : ∀ k, P[f k | m] ≤ᵐ[P] fun _ => u k) (hs : HasSum u c) :
    (∀ᵐ x ∂P, Summable (fun k => f k x)) ∧
    Integrable (fun x => ∑' k, f k x) P ∧
    ∀ᵐ x ∂P, P[fun y => ∑' k, f k y | m] x ≤ c := by
  have he (k : ℕ) (x : Ω) : ‖f k x‖ = f k x := Real.norm_of_nonneg (hp k x)
  have hi (k : ℕ) : (∫ x, ‖f k x‖ ∂P) ≤ u k := by
    simp only [he]
    rw [← integral_condExp (f := f k) hm]
    simpa using integral_mono_ae integrable_condExp (integrable_const (u k)) (hb k)
  have hpos (k : ℕ) : 0 ≤ ∫ x, ‖f k x‖ ∂P := integral_nonneg fun _ => norm_nonneg _
  have hsum := hs.summable.of_nonneg_of_le hpos hi
  have hfin : (∑' k, ∫⁻ x, ‖f k x‖ₑ ∂P) ≠ ∞ := by
    simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hf _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg hpos hsum]
    exact ENNReal.ofReal_ne_top
  have hae (k : ℕ) : AEMeasurable (fun x => ‖f k x‖ₑ) P := (hf k).1.eNorm
  have hlin : (∫⁻ x, ∑' k, ‖f k x‖ₑ ∂P) ≠ ∞ := by rw [lintegral_tsum hae]; exact hfin
  have ha : ∀ᵐ x ∂P, Summable (fun k => f k x) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hae) hlin] with x hx
    simpa only [he] using (tsum_eNorm_ne_top_iff_summable_norm.mp hx.ne)
  have hm' (k : ℕ) := (hf k).aestronglyMeasurable
  have hn (k : ℕ) : 0 ≤ᵐ[P] P[f k | m] := condExp_nonneg (.of_forall (hp k))
  refine ⟨ha,⟨AEStronglyMeasurable.tsum hm',?_⟩,?_⟩
  · have eq : (fun x => ‖∑' k, f k x‖ₑ) =ᵐ[P] fun x => ∑' k, ‖f k x‖ₑ := by
      filter_upwards [ha] with x hx
      rw [Real.eNorm_eq_ofReal (tsum_nonneg (fun k => hp k x)),
        ENNReal.ofReal_tsum_of_nonneg (fun k => hp k x) hx]
      exact tsum_congr fun k => (Real.eNorm_eq_ofReal (hp k x)).symm
    rw [hasFiniteIntegral_iff_eNorm,lintegral_congr_ae eq]
    exact hlin.lt_top
  · filter_upwards [condExp_tsum (m := m) hm' hfin,ae_all_iff.mpr hn,ae_all_iff.mpr hb]
      with x hx hx₀ hxu
    rw [hx]
    have hs' := hs.summable.of_nonneg_of_le hx₀ hxu
    exact (hs'.tsum_le_tsum hxu hs.summable).trans_eq hs.tsum_eq

theorem norm_series {U : Type*} [NormedAddCommGroup U]
    {ℱ : Filtration ℕ mΩ} {R : ℕ → Ω → U} {v : ℕ → ℝ} {n : ℕ} {c : ℝ}
    (h : ∀ k ≥ n, Integrable (R k) P ∧
      ∀ᵐ x ∂P, P[fun y => ‖R k y‖ | ℱ k] x ≤ v k)
    (hs : HasSum (fun k => if n ≤ k then v k else 0) c) :
    (∀ᵐ x ∂P, Summable (fun k : ℕ => if n ≤ k then ‖R k x‖ else 0)) ∧
    Integrable (normTotal n R) P ∧ ∀ᵐ x ∂P, P[normTotal n R | ℱ n] x ≤ c := by
  let f := fun k x => if n ≤ k then ‖R k x‖ else 0
  have hi (k : ℕ) : Integrable (f k) P := by
    by_cases hk : n ≤ k
    · simpa only [f,ite_eq_left hk] using (h k hk).1.norm
    · simpa only [f,ite_eq_right hk] using (integrable_const (μ := P) (0:ℝ))
  have hp (k : ℕ) (x : Ω) : 0 ≤ f k x := by unfold f; split <;> positivity
  refine conditional_series (ℱ.le n) hi hp (fun k => ?_) hs
  by_cases hk : n ≤ k
  · have hc := condExp_mono (m := ℱ n)
      (integrable_condExp (μ := P) (m := ℱ k) (f := fun y => ‖R k y‖))
      (integrable_const (v k)) (h k hk).2
    rw [condExp_const (ℱ.le n)] at hc
    simp only [ite_eq_left hk]
    exact (condExp_condExp_of_le (ℱ.mono hk) (ℱ.le k)).symm.le.trans hc
  · simp only [ite_eq_right hk,condExp_const (ℱ.le n)]
    exact .of_forall fun _ => le_rfl

end Remainder

end CQL.TransverseEscape
