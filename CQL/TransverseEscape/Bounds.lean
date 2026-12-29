module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Uniform derivative and remainder estimates

December 24, Appendix A, lines 2587–2602 and 2616–2625.
The product uses the maximum norm, so the graph of a map with derivative
bounded by one has the same bound. The Taylor estimate remains valid when
the endpoint of a stochastic step lies outside the neighborhood on which
the drift is controlled.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter
open scoped Topology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Uniform first derivative bound and a Lipschitz bound for that derivative. -/
structure Bound (f : E → F) (C D : ℝ) : Prop where
  diff : Differentiable ℝ f
  first : ∀ x, ‖fderiv ℝ f x‖ ≤ C
  second : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ D * ‖x - y‖

namespace Bound
variable {f : E → F} {g : F → G} {C D P Q : ℝ}

theorem nonneg (hf : Bound f C D) : 0 ≤ C :=
  (norm_nonneg _).trans (hf.first 0)

theorem mono (hf : Bound f C D) (hc : C ≤ P) (hd : D ≤ Q) : Bound f P Q :=
  ⟨hf.diff, fun x => (hf.first x).trans hc,
    fun x y => (hf.second x y).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))⟩

theorem linear (L : E →L[ℝ] F) (h : ‖L‖ ≤ C) : Bound L C 0 := by
  refine ⟨L.differentiable, fun x => ?_, fun x y => ?_⟩
  · rw [L.fderiv]
    exact h
  · simp [L.fderiv]

theorem zero_map (hc : 0 ≤ C) (hd : 0 ≤ D) : Bound (fun _ : E => (0 : F)) C D := by
  refine ⟨differentiable_const _, fun x => ?_, fun x y => ?_⟩
  · simpa using hc
  · simpa using mul_nonneg hd (norm_nonneg (x-y))

theorem lip (hf : Bound f C D) (x y : E) : ‖f x - f y‖ ≤ C * ‖x-y‖ :=
  (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.diff z) (fun z _ => hf.first z) (mem_univ y) (mem_univ x)

theorem taylor (hf : Bound f C D) (hd : 0 ≤ D) (x y : E) :
    ‖f y - f x - fderiv ℝ f x (y-x)‖ ≤ D * ‖y-x‖^2 := by
  rw [sq, ← mul_assoc]
  apply (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hf.diff z) _ (Metric.mem_closedBall_self (norm_nonneg _))
    (Metric.mem_closedBall.mpr (dist_eq_norm y x).le)
  intro z hz
  exact (hf.second z x).trans (mul_le_mul_of_nonneg_left
    ((dist_eq_norm z x).symm.le.trans (Metric.mem_closedBall.mp hz)) hd)

/-- The two terms in the derivative Lipschitz bound arise by changing
one factor at a time in the chain rule. -/
theorem comp (hg : Bound g P Q) (hf : Bound f C D) (hq : 0 ≤ Q) :
    Bound (g ∘ f) (P*C) (Q*C*C + P*D) := by
  refine ⟨hg.diff.comp hf.diff, fun x => ?_, fun x y => ?_⟩
  · rw [fderiv_comp _ (hg.diff (f x)) (hf.diff x)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hg.first _) (hf.first _) (norm_nonneg _) hg.nonneg)
  rw [fderiv_comp _ (hg.diff (f x)) (hf.diff x),
    fderiv_comp _ (hg.diff (f y)) (hf.diff y)]
  let A := fderiv ℝ g (f x)
  let B := fderiv ℝ g (f y)
  let L := fderiv ℝ f x
  let M := fderiv ℝ f y
  have he : A.comp L - B.comp M = (A-B).comp L + B.comp (L-M) := by
    ext z
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      add_apply, map_sub]
    abel
  have h₁ : ‖A-B‖ ≤ Q * (C * ‖x-y‖) :=
    (hg.second _ _).trans (mul_le_mul_of_nonneg_left (hf.lip x y) hq)
  have hc := hf.nonneg
  have hp := hg.nonneg
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add
    (((A-B).opNorm_comp_le L).trans (mul_le_mul h₁ (hf.first _) (norm_nonneg _) (by positivity)))
    ((B.opNorm_comp_le (L-M)).trans
      (mul_le_mul (hg.first _) (hf.second x y) (norm_nonneg _) hp))).trans ?_)
  exact le_of_eq (by ring)

theorem scale (hf : Bound f C D) {t : ℝ} (ht : 0 ≤ t) :
    Bound (fun x => t • f x) (t*C) (t*D) := by
  refine ⟨hf.diff.const_smul t, fun x => ?_, fun x y => ?_⟩
  · rw [fderiv_fun_const_smul (hf.diff x), norm_smul, Real.norm_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (hf.first x) ht
  rw [fderiv_fun_const_smul (hf.diff x), fderiv_fun_const_smul (hf.diff y),
    ← smul_sub, norm_smul, Real.norm_of_nonneg ht, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.second x y) ht

theorem add {k : E → F} (hf : Bound f C D) (hk : Bound k P Q) :
    Bound (fun x => f x + k x) (C+P) (D+Q) := by
  refine ⟨hf.diff.add hk.diff, fun x => ?_, fun x y => ?_⟩
  · rw [fderiv_fun_add (hf.diff x) (hk.diff x)]
    exact (norm_add_le _ _).trans (add_le_add (hf.first _) (hk.first _))
  rw [fderiv_fun_add (hf.diff x) (hk.diff x), fderiv_fun_add (hf.diff y) (hk.diff y),
    add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.second _ _) (hk.second _ _))

theorem sub {k : E → F} (hf : Bound f C D) (hk : Bound k P Q) :
    Bound (fun x => f x - k x) (C+P) (D+Q) := by
  refine ⟨hf.diff.sub hk.diff, fun x => ?_, fun x y => ?_⟩
  · rw [fderiv_fun_sub (hf.diff x) (hk.diff x)]
    exact (norm_sub_le _ _).trans (add_le_add (hf.first _) (hk.first _))
  rw [fderiv_fun_sub (hf.diff x) (hk.diff x), fderiv_fun_sub (hf.diff y) (hk.diff y),
    sub_sub_sub_comm, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hf.second _ _) (hk.second _ _))

theorem graph (hf : Bound f 1 D) (hd : 0 ≤ D) :
    Bound (fun x => (f x, x)) 1 D := by
  have he (x : E) : fderiv ℝ (fun y => (f y, y)) x =
      (fderiv ℝ f x).prod (ContinuousLinearMap.id ℝ E) :=
    ((hf.diff x).hasFDerivAt.prodMk (hasFDerivAt_id x)).fderiv
  refine ⟨hf.diff.prodMk differentiable_id, fun x => ?_, fun x y => ?_⟩
  · rw [he, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    exact max_le (hf.first _) (ContinuousLinearMap.norm_id_le)
  have he' : (fderiv ℝ f x).prod (ContinuousLinearMap.id ℝ E) -
        (fderiv ℝ f y).prod (ContinuousLinearMap.id ℝ E) =
      (fderiv ℝ f x - fderiv ℝ f y).prod (0 : E →L[ℝ] E) := by
    ext z <;> simp
  rw [he, he, he', ContinuousLinearMap.opNorm_prod, Prod.norm_def, norm_zero]
  exact max_le (hf.second x y) (mul_nonneg hd (norm_nonneg _))

end Bound

end CQL.TransverseEscape
