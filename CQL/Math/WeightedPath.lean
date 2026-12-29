module

public import CQL.Math.LinearObservation
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Weighted displacements of nonlinear integral curves

On a closed interval with bounded weighted displacement, a first-order
approximation to the vector field yields a window with bounded forcing.
-/

@[expose] public section
noncomputable section
namespace CQL.LinearStability
open Set Filter Metric
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def weighted (α : ℝ) (p : E) (γ : ℝ → E) (t : ℝ) : E :=
  Real.exp (α * t) • (γ t - p)

theorem weighted_norm (α : ℝ) (p : E) (γ : ℝ → E) (t : ℝ) :
    ‖weighted α p γ t‖ = Real.exp (α * t) * dist (γ t) p := by
  rw [weighted,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,dist_eq_norm]

theorem weighted_zero (α : ℝ) (p : E) (γ : ℝ → E) :
    weighted α p γ 0 = γ 0 - p := by simp [weighted]

theorem weighted_continuous {γ : ℝ → E} {s : Set ℝ} (h : ContinuousOn γ s) (α : ℝ) (p : E) :
    ContinuousOn (weighted α p γ) s :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id')).continuousOn.smul
    (h.sub continuousOn_const)

def Remainder (F : E → E) (A : Module.End ℝ E) (p : E) (δ r : ℝ) : Prop :=
  ∀ x ∈ closedBall p r, ‖F x - A (x - p)‖ ≤ δ * ‖x - p‖

variable {F : E → E} {A : Module.End ℝ E} {p : E} {δ r T : ℝ} {γ : ℝ → E}

theorem remainder_ball {U : Set E} (hu : U ∈ 𝓝 p) (hF : DifferentiableAt ℝ F p)
    (hp : F p = 0) (hd : 0 < δ) :
    ∃ r > (0:ℝ), closedBall p r ⊆ U ∧ Remainder F (fderiv ℝ F p).toLinearMap p δ r := by
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hu (hF.hasFDerivAt.isLittleO.bound hd))
  refine ⟨r,hr,fun x hx => (hs hx).1,fun x hx => ?_⟩
  have he : ‖F x - F p - (fderiv ℝ F p) (x - p)‖ ≤ δ * ‖x - p‖ := (hs hx).2
  rw [hp,sub_zero] at he
  exact he

theorem weighted_window (hr : Remainder F A p δ r) (hd : 0 ≤ δ)
    (hc : IsIntegralCurveOn γ (fun _ => F) (Icc 0 T))
    (hk : MapsTo γ (Icc 0 T) (closedBall p r)) (α : ℝ)
    {M : ℝ} (hM : ∀ t ∈ Icc 0 T, ‖weighted α p γ t‖ ≤ M) :
    Window A α (δ * M) T (weighted α p γ) := by
  intro t ht
  let c := Real.exp (α * t)
  refine ⟨c • (F (γ t) - A (γ t - p)),?_,?_⟩
  · have hc' : 0 < c := Real.exp_pos _
    rw [norm_smul, Real.norm_of_nonneg hc'.le]
    calc
      _ ≤ c * (δ * ‖γ t - p‖) := mul_le_mul_of_nonneg_left (hr _ (hk ht)) hc'.le
      _ = δ * ‖weighted α p γ t‖ := by rw [weighted_norm,dist_eq_norm]; unfold c; ring
      _ ≤ δ * M := mul_le_mul_of_nonneg_left (hM t ht) hd
  · have hder : HasDerivAt (fun s => Real.exp (α * s)) (c * α) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul α).exp
    apply (hder.hasDerivWithinAt.smul ((hc t ht).sub_const p)).congr_deriv
    change c • F (γ t) + (c * α) • (γ t - p) =
      A (c • (γ t - p)) + α • c • (γ t - p) + c • (F (γ t) - A (γ t - p))
    rw [map_smul,smul_sub c (F (γ t)),mul_comm c α,mul_smul]
    abel

end CQL.LinearStability
