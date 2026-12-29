module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth intersection of two sign conditions

Only the two open positive faces of the boundary are used for
orientation, and there the normal is positively rescaled.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open Real
open scoped ContDiff

def gate (a b : ℝ) : ℝ :=
  a * smoothTransition b + b * smoothTransition a -
    smoothTransition (-a) - smoothTransition (-b)

theorem gate_swap (a b : ℝ) : gate a b = gate b a := by
  unfold gate
  ring

theorem gate_neg {a b : ℝ} (hb : b < 0) : gate a b < 0 := by
  rw [gate, smoothTransition.zero_of_nonpos hb.le, mul_zero, zero_add]
  exact sub_neg_of_lt ((sub_nonpos.mpr
    ((mul_nonpos_of_nonpos_of_nonneg hb.le (smoothTransition.nonneg _)).trans
      (smoothTransition.nonneg _))).trans_lt (smoothTransition.pos_of_pos (neg_pos.mpr hb)))

theorem gate_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < gate a b := by
  rw [gate, smoothTransition.zero_of_nonpos (neg_nonpos.mpr ha.le),
    smoothTransition.zero_of_nonpos (neg_nonpos.mpr hb.le), sub_zero, sub_zero]
  exact add_pos (mul_pos ha (smoothTransition.pos_of_pos hb))
    (mul_pos hb (smoothTransition.pos_of_pos ha))

theorem gate_zero {b : ℝ} (hb : 0 ≤ b) : gate 0 b = 0 := by
  simp [gate, smoothTransition.zero_of_nonpos (neg_nonpos.mpr hb)]

theorem gate_faces {a b : ℝ} (h : gate a b = 0) (hd : a = 0 → b ≠ 0) :
    (a = 0 ∧ 0 < b) ∨ (b = 0 ∧ 0 < a) := by
  have ha := le_of_not_gt fun h' : a < 0 => (gate_neg (a := b) h').ne ((gate_swap b a).trans h)
  have hb := le_of_not_gt fun h' : b < 0 => (gate_neg (a := a) h').ne h
  rcases ha.eq_or_lt with he | hp
  · exact .inl ⟨he.symm, lt_of_le_of_ne hb (hd he.symm).symm⟩
  rcases hb.eq_or_lt with he | hq
  · exact .inr ⟨he.symm, hp⟩
  exact ((gate_pos hp hq).ne h.symm).elim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {x : E}

theorem gate_smooth (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => gate (f x) (g x)) := by
  have p : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  exact (((hf.mul (p.comp hg)).add (hg.mul (p.comp hf))).sub
    (p.comp hf.neg)).sub (p.comp hg.neg)

private theorem flat (hf : ContDiff ℝ ∞ f) (hx : f x ≤ 0) :
    HasFDerivAt (fun y => smoothTransition (f y)) (0 : E →L[ℝ] ℝ) x := by
  have h : IsLocalMin (fun y => smoothTransition (f y)) x :=
    Filter.Eventually.of_forall fun y => (smoothTransition.zero_of_nonpos hx).trans_le
      (smoothTransition.nonneg (f y))
  have hd : DifferentiableAt ℝ (fun y => smoothTransition (f y)) x :=
    ((show ContDiff ℝ ∞ smoothTransition from smoothTransition.contDiff).comp hf).differentiable
      (by simp) x
  exact h.hasFDerivAt_eq_zero hd.hasFDerivAt ▸ hd.hasFDerivAt

theorem gate_deriv (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hx : f x = 0) (hy : 0 < g x) :
    fderiv ℝ (fun y => gate (f y) (g y)) x =
      smoothTransition (g x) • fderiv ℝ f x := by
  have p : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have h := ((((hf.differentiable (by simp) x).hasFDerivAt.mul
    (((p.comp hg).differentiable (by simp) x).hasFDerivAt)).add
    ((hg.differentiable (by simp) x).hasFDerivAt.mul (flat hf hx.le))).sub
    (flat hf.neg (neg_nonpos.mpr hx.ge))).sub (flat hg.neg (neg_nonpos.mpr hy.le))
  simpa only [gate, Pi.mul_def, Pi.sub_def, Pi.add_def, Function.comp_def, hx, smoothTransition.zero, zero_smul, smul_zero,
    add_zero, zero_add, sub_zero] using h.fderiv

end CQL.Projection
