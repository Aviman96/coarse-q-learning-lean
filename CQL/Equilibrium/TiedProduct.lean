module

public import CQL.Equilibrium.TiedBounds
import Mathlib.Tactic.Linarith

/-!
# Block estimates and the second derivative product in B.6

At two arbitrary points of the fixed ball, one small factor is
available on each route through an intermediate coordinate. Use
the row-sum estimates directly so that the constant is independent
of the number of coordinates after choosing the B.5 constant.
-/

@[expose] public section
noncomputable section
open Finset Metric
namespace CQL.TiedBounds

variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {u : Valuation S} {a : Selector T.support} {r η C : ℝ}

omit [Fintype S] in
private theorem subrow (D : Valuation S →L[ℝ] Valuation S) (s : S) (v : Valuation S)
    (I : Finset S) {A M : ℝ} (hA : 0 ≤ A) (hv : ∀ i ∈ I, |v i| ≤ A)
    (hD : (∑ i ∈ I, |D (Pi.single i 1) s|) ≤ M) :
    (∑ i ∈ I, |v i * D (Pi.single i 1) s|) ≤ M * A := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hD hA)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hv i hi) (abs_nonneg _)

private theorem row_apply (D : Valuation S →L[ℝ] Valuation S) (s : S) (v : Valuation S) :
    |D v s| ≤ ∑ i : S, |v i * D (Pi.single i 1) s| := by
  have hz : (∑ i, v i • (Pi.single i 1 : Valuation S)) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  nth_rw 1 [← hz]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.abs_sum_le_sum_abs _ _

private theorem row_bound (D : Valuation S →L[ℝ] Valuation S) (s : S) (v : Valuation S)
    {M : ℝ} (hD : (∑ i, |D (Pi.single i 1) s|) ≤ M) : |D v s| ≤ M * ‖v‖ :=
  (row_apply D s v).trans (subrow D s v univ (norm_nonneg _) (fun i _ => norm_le_pi_norm v i) hD)

variable (h : TiedBounds T u a r η C)
  {β : Sensitivity} {v w : Valuation S}

include h in
theorem directional (hβ : 1 ≤ β) (hv : v ∈ closedBall u r) (z : Valuation S)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw : ∀ i ∈ WinningClasses a, |z i| ≤ A)
    (hl : ∀ i ∉ WinningClasses a, |z i| ≤ B) :
    ‖fderiv ℝ (assessment T β) v z‖ ≤
      C * (β : ℝ) * A + C * (β : ℝ) * Real.exp (-((β : ℝ)*η)) * B := by
  have hc := h.const_pos
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun s => ?_
  let D := fderiv ℝ (assessment T β) v
  classical
  let W := univ.filter fun k => k ∈ WinningClasses a
  let L := univ.filter fun k => k ∉ WinningClasses a
  have wh (k : S) (hk : k ∈ W) := hw k (Finset.mem_filter.mp hk).2
  have lh (k : S) (hk : k ∈ L) : k ∉ WinningClasses a := (Finset.mem_filter.mp hk).2
  have sub : (∑ k ∈ W, |D (Pi.single k 1) s|) ≤ C * (β : ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ W) fun k _ _ => abs_nonneg _).trans
      (h.row β hβ v hv s)
  refine (row_apply D s z).trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun k => k ∈ WinningClasses a)]
  exact add_le_add (subrow D s z W hA wh sub) (subrow D s z L hB (fun k hk =>
    hl k (lh k hk)) (h.loserCols β hβ v hv s L lh))

include h in
theorem derivative_product (hβ : 1 ≤ β) (hv : v ∈ closedBall u r) (hw : w ∈ closedBall u r) :
    ‖(fderiv ℝ (assessment T β) v).comp (fderiv ℝ (assessment T β) w)‖ ≤
      2 * C^2 * (β : ℝ)^2 * Real.exp (-((β : ℝ)*η)) := by
  have hc := h.const_pos
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let D := fderiv ℝ (assessment T β) w
  have win (i : S) (hi : i ∈ WinningClasses a) :
      |D x i| ≤ C * (β : ℝ) * Real.exp (-((β : ℝ)*η)) * ‖x‖ :=
    row_bound D i x (h.winnerRow β hβ w hw i hi)
  have lose (i : S) (_ : i ∉ WinningClasses a) :
      |D x i| ≤ C * (β : ℝ) * ‖x‖ :=
    row_bound D i x (h.row β hβ w hw i)
  apply (h.directional hβ hv (D x) (by positivity) (by positivity) win lose).trans
  exact le_of_eq (by ring)

end CQL.TiedBounds
