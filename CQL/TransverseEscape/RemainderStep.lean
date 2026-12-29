module

public import CQL.TransverseEscape.RemainderTaylor

/-!
# Conditional estimate for each stopped step

December 24, Appendix A, lines 2616–2625.
The Taylor term uses the second moment of the original innovation.
The first-moment loss controls the truncation correction. No fourth
moment of the original innovation is needed.
-/

@[expose] public section
noncomputable section
namespace CQL.TransverseEscape
open MeasureTheory Filter Set
open scoped Topology

namespace Remainder

theorem combine {Ω U : Type*} [NormedAddCommGroup U] {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {R : Ω → U} {f g : Ω → ℝ} {a b C D : ℝ}
    (hr : AEStronglyMeasurable R P) (hf : Integrable f P) (hg : Integrable g P)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ᵐ x ∂P, ‖R x‖ ≤ a * f x + b * g x)
    (hc : P[f | m] ≤ᵐ[P] fun _ => C) (hd : P[g | m] ≤ᵐ[P] fun _ => D) :
    Integrable R P ∧ ∀ᵐ x ∂P, P[fun y => ‖R y‖ | m] x ≤ a*C + b*D := by
  have hi : Integrable (a • f) P := hf.const_mul a
  have hj : Integrable (b • g) P := hg.const_mul b
  have hR : Integrable R P := (hi.add hj).mono' hr h
  refine ⟨hR,?_⟩
  have he := (condExp_mono hR.norm (hi.add hj) h).trans (condExp_add hi hj m).le
  filter_upwards [he,condExp_smul (μ := P) a f m,condExp_smul (μ := P) b g m,hc,hd]
    with x hx h₁ h₂ h₃ h₄
  rw [Pi.add_apply,h₁,h₂,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at hx
  exact hx.trans (add_le_add (mul_le_mul_of_nonneg_left h₃ ha)
    (mul_le_mul_of_nonneg_left h₄ hb))

end Remainder

variable {Ω E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {F : E → E} {p : E} {Y : E → U} {A : E → U →L[ℝ] U}
    {d K r χ : ℝ} {W : ℕ → Ω → E} {V : ℕ → Ω → U} {n k : ℕ}
variable [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} [MeasurableSpace E] [MeasurableSpace U] [BorelSpace U]
    [FiniteDimensional ℝ U] {N Z : ℕ → Ω → E} {C : ℝ} {g : ℝ → ℝ}

/-- Conditional expected norm of the actual, stopped Taylor error at date
`k`, with the first exit allowed to occur at `k+1`. -/
theorem Chart.error_step (h : Chart F p Y A d K r) (hχ : 0 < χ)
    (hw : ∀ i, StronglyMeasurable[ℱ i] (W i))
    (hrec : ∀ᵐ x ∂P, ∀ i, W (i+1) x = W i x + gain χ i • (F (W i x) + N i x))
    (hT : ∀ i, TruncationBounds P (ℱ i) (ℱ (i+1)) (N i) (Z i)
      (fun x => fderiv ℝ Y (W i x) (N i x)) (V i) (truncationLevel i) C g)
    (hV : ∀ i x, V i x = fderiv ℝ Y (W i x) (Z i x)) (hnk : n ≤ k) :
    let R := errorStep (inBall W p r) n χ Y A W V k
    Integrable R P ∧ ∀ᵐ x ∂P, P[fun y => ‖R y‖ | ℱ k] x ≤
      2*K*(gain χ k)^2*(K^2 + C) +
        gain χ k*K*(2*g (truncationLevel k) / truncationLevel k) := by
  intro R
  have ht := hT k
  have hh : StronglyMeasurable[ℱ (k+1)] R :=
    Remainder.known h hw ht.projectedTruncation.known.stronglyMeasurable hnk
  have hi := ht.raw.moment.norm.integrable_sq
  have hj := (ht.lossMoment.integrable one_le_two).norm
  have hu := condExp_add (integrable_const (K^2)) hi (ℱ k)
  rw [condExp_const (ℱ.le k)] at hu
  have ha := gain_pos hχ k
  have hk := h.bound
  refine Remainder.combine ((hh.mono (ℱ.le _)).aestronglyMeasurable)
    ((integrable_const (K^2)).add hi) hj (by positivity) (by positivity) ?_ ?_ ht.loss
  · filter_upwards [hrec] with x hx
    exact Remainder.norm_bound h hχ (hx k) (hV k x) hnk
  · filter_upwards [hu,ht.raw.upper] with x hx hb
    rw [hx,Pi.add_apply]
    exact add_le_add_right hb _

end CQL.TransverseEscape
