module

public import CQL.ShiftGraph.Form

/-!
# Closure under directional differentiation

The direction is independent of the translation magnitude. Iteration
allows the state determinant to be differentiated in every coordinate,
including the real sensitivity variable.
-/

@[expose] public section
noncomputable section
namespace CQL.ShiftGraph
open CQL.RealExp Set Filter
open scoped NNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Form.direction {f : ℝ≥0 → E → ℝ} (hf : Form f) (w : E) :
    Form (fun t x => fderiv ℝ (f t) x w) := by
  induction hf with
  | const a =>
    simp only [fderiv_fun_const,Pi.zero_apply,zero_apply]
    exact Form.const 0
  | base =>
    simp only [fderiv_fun_const,Pi.zero_apply,zero_apply]
    exact Form.const 0
  | linear L =>
    simp only [L.fderiv]
    exact Form.const _
  | @add f g hf hg u v =>
    convert u.add v using 1
    funext t x
    rw [fderiv_fun_add (hf.diff t x) (hg.diff t x)]
    rfl
  | @sub f g hf hg u v =>
    convert u.sub v using 1
    funext t x
    rw [fderiv_fun_sub (hf.diff t x) (hg.diff t x)]
    rfl
  | @mul f g hf hg u v =>
    convert (hf.mul v).add (hg.mul u) using 1
    funext t x
    rw [fderiv_fun_mul (hf.diff t x) (hg.diff t x)]
    rfl
  | @inv f hf h u =>
    have hh := (hf.mul hf).inv fun t x => mul_ne_zero (h t x) (h t x)
    convert ((Form.const 0).sub hh).mul u using 1
    funext t x
    have e := (hasDerivAt_inv (h t x)).comp_hasFDerivAt x (hf.diff t x).hasFDerivAt
    simp only [Function.comp_def] at e
    rw [e.fderiv,zero_sub,pow_two]
    rfl
  | @exp f hf u =>
    convert hf.exp.mul u using 1
    funext t x
    rw [fderiv_exp (hf.diff t x)]
    rfl

end CQL.ShiftGraph
