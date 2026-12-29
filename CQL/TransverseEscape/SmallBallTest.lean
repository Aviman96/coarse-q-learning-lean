module

public import CQL.TransverseEscape.SmallBallMoments

/-!
# A conditional Paley–Zygmund estimate

December 24, Appendix A, physical p. 59, lines 2651–2655. We test by
a quadratic inequality for every rational parameter on one common event
of probability one and then extend to real parameters by continuity.
The optimizing parameter may therefore depend on the observed history.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace CQL.TransverseEscape

variable {Ω E : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} [IsProbabilityMeasure P]

/-- Conditional quadratic tests for a tail probability. Both moments and the
probability on the right are taken under the same conditional expectation. -/
theorem smallBall_conditional_test (hm : m ≤ mΩ) {Z : Ω → E}
    (hZ₂ : MemLp Z 2 P) (hZ₄ : MemLp Z 4 P) (a : ℝ) :
    ∀ᵐ x ∂P, ∀ t : ℝ,
      2 * |t| * (P[fun y => ‖Z y‖ ^ 2 | m] x - a ^ 2) ≤
        |t| ^ 2 * P[fun y => ‖Z y‖ ^ 4 | m] x +
          P[({y | a ≤ ‖Z y‖}.indicator (fun _ => (1 : ℝ))) | m] x := by
  let U := fun x => ‖Z x‖ ^ 2
  let V := fun x => ‖Z x‖ ^ 4
  let A := {x | a ≤ ‖Z x‖}
  let I := A.indicator (fun _ => (1 : ℝ))
  have hU : Integrable U P := hZ₂.norm.integrable_sq
  have hV : Integrable V P := smallBall_integrable_fourth hZ₄
  have hI : Integrable I P := (integrable_const (1 : ℝ)).indicator₀
    (aestronglyMeasurable_const.nullMeasurableSet_le hZ₂.aestronglyMeasurable.norm)
  have hc : Integrable (fun _ => a ^ 2) P := integrable_const _
  have hr : ∀ᵐ x ∂P, ∀ q : ℚ, 2 * |(q : ℝ)| * (P[U | m] x - a ^ 2) ≤
      |(q : ℝ)| ^ 2 * P[V | m] x + P[I | m] x := by
    refine ae_all_iff.mpr fun q => ?_
    let t := |(q : ℝ)|
    have ht : 0 ≤ t := abs_nonneg _
    have hpt : (2 * t) • (U - fun _ => a ^ 2) ≤ᵐ[P] t ^ 2 • V + I := by
      refine .of_forall fun x => ?_
      change 2 * t * (‖Z x‖ ^ 2 - a ^ 2) ≤ t ^ 2 * ‖Z x‖ ^ 4 +
        A.indicator (fun _ => (1 : ℝ)) x
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx]
        linarith only [sq_nonneg (t * ‖Z x‖ ^ 2 - 1), mul_nonneg ht (sq_nonneg a)]
      · rw [Set.indicator_of_notMem hx, add_zero]
        have hlt : ‖Z x‖ < a := lt_of_not_ge hx
        have hle := pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
        exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hle)).trans
          (by positivity)
    have hmono := condExp_mono (m := m) ((hU.sub hc).smul (2 * t))
      ((hV.smul (t ^ 2)).add hI) hpt
    filter_upwards [hmono, condExp_smul (μ := P) (2 * t) (U - fun _ => a ^ 2) m,
      condExp_sub hU hc m, condExp_add (hV.smul (t ^ 2)) hI m,
      condExp_smul (μ := P) (t ^ 2) V m] with x hx h₁ h₂ h₃ h₄
    rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply, condExp_const hm, h₃, Pi.add_apply, h₄,
      Pi.smul_apply] at hx
    exact hx
  filter_upwards [hr] with x hx
  intro t
  refine Rat.denseRange_cast.induction_on t ?_ hx
  exact isClosed_le (by fun_prop) (by fun_prop)

/-- Optimization of the quadratic tests. The scale `v` can depend on the history. -/
theorem smallBall_optimization {u w p a v d C : ℝ}
    (hd : 0 < d) (hC : 0 < C) (hv : 0 < v)
    (hu : d * v / 2 ≤ u - a) (hw : w ≤ C * v ^ 2)
    (ht : ∀ t : ℝ, 2 * |t| * (u - a) ≤ |t| ^ 2 * w + p) :
    d ^ 2 / (4 * C) ≤ p := by
  let t := d / (2 * C * v)
  have ht₀ : 0 < t := by unfold t; positivity
  have h := ht t
  rw [abs_of_pos ht₀] at h
  calc
    d ^ 2 / (4 * C) = 2 * t * (d * v / 2) - t ^ 2 * (C * v ^ 2) := by
      unfold t
      field_simp
      ring
    _ ≤ 2 * t * (u - a) - t ^ 2 * w :=
      sub_le_sub (mul_le_mul_of_nonneg_left hu (by positivity))
        (mul_le_mul_of_nonneg_left hw (sq_nonneg _))
    _ ≤ p := by linarith only [h]

end CQL.TransverseEscape
