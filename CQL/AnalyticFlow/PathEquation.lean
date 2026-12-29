module

public import CQL.AnalyticFlow.Superposition
public import CQL.AnalyticFlow.Primitive
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# An analytic family solving the rescaled integral equation

Use a common unit interval. The signed duration multiplies the integral
operator, so at duration zero the derivative in the path is the identity.
-/

@[expose] public section
noncomputable section

namespace CQL.AnalyticFlow

open Set Filter
open scoped unitInterval Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {D : Set E} {F : E → E} {x : E}

private def equation (F : E → E) (p : (E × ℝ) × C(I, E)) : C(I, E) :=
  p.2 - (ContinuousMap.const I p.1.1 + p.1.2 • primitive (postcomp F p.2))

private theorem analytic_equation (h : AnalyticAt ℝ F x) :
    AnalyticAt ℝ (equation F) ((x, 0), ContinuousMap.const I x) := by
  let c : E →L[ℝ] C(I, E) := ContinuousLinearMap.const ℝ I
  have ha : AnalyticAt ℝ (fun p : (E × ℝ) × C(I, E) => c p.1.1)
      ((x, 0), ContinuousMap.const I x) :=
    (c.analyticAt _).comp (analyticAt_fst.comp analyticAt_fst)
  have hb : AnalyticAt ℝ (fun p : (E × ℝ) × C(I, E) => primitive (postcomp F p.2))
      ((x, 0), ContinuousMap.const I x) :=
    ((primitive (E := E)).analyticAt _).comp
      ((analyticAt_postcomp_const I h).comp_of_eq
        (x := ((x, (0 : ℝ)), ContinuousMap.const I x)) analyticAt_snd rfl)
  exact analyticAt_snd.fun_sub
    (ha.fun_add ((analyticAt_snd.comp analyticAt_fst).fun_smul hb))

private theorem invertible_equation (h : AnalyticAt ℝ F x) :
    (fderiv ℝ (equation F) ((x, 0), ContinuousMap.const I x) ∘L
      .inr ℝ (E × ℝ) C(I, E)).IsInvertible := by
  have hd := (analytic_equation h).differentiableAt.hasFDerivAt.comp (ContinuousMap.const I x)
    (hasFDerivAt_prodMk_right (x, (0 : ℝ)) (ContinuousMap.const I x))
  have he : equation F ∘ (fun u : C(I, E) => ((x, (0 : ℝ)), u)) =
      fun u => u - ContinuousMap.const I x := by
    funext u
    simp [equation]
  rw [he] at hd
  refine ⟨ContinuousLinearEquiv.refl ℝ C(I, E), ?_⟩
  exact ((hasFDerivAt_id (𝕜 := ℝ) (ContinuousMap.const I x)).sub_const
    (ContinuousMap.const I x)).unique hd

/-- A common path space for the analytic integral equation. Near `(x,0)` the
entire path lies in the prescribed open set. -/
theorem analytic_paths (hD : IsOpen D) (hx : x ∈ D) (h : AnalyticAt ℝ F x) :
    ∃ u : E × ℝ → C(I, E), u (x, 0) = ContinuousMap.const I x ∧
      AnalyticAt ℝ u (x, 0) ∧ ∀ᶠ p in 𝓝 (x, (0 : ℝ)),
        (∀ s : I, u p s ∈ D) ∧
        u p = ContinuousMap.const I p.1 + p.2 • primitive (postcomp F (u p)) := by
  have ha : ContDiffAt ℝ ω (equation F) ((x, 0), ContinuousMap.const I x) :=
    (analytic_equation h).contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hi := invertible_equation h
  let u := ha.implicitFunction hn hi
  have hu : u (x, 0) = ContinuousMap.const I x := ha.implicitFunction_apply_self hn hi
  have han : AnalyticAt ℝ u (x, 0) := (ha.contDiffAt_implicitFunction hn hi).analyticAt
  refine ⟨u, hu, han, ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hx)
  have ht : Tendsto u (𝓝 (x, (0 : ℝ))) (𝓝 (ContinuousMap.const I x)) :=
    hu ▸ han.continuousAt.tendsto
  filter_upwards [ht (Metric.ball_mem_nhds _ hr), ha.eventually_apply_implicitFunction hn hi]
    with p hp he
  constructor
  · intro s
    apply hball
    rw [Set.mem_preimage] at hp
    rw [Metric.mem_ball, dist_eq_norm] at hp ⊢
    exact lt_of_le_of_lt ((u p - ContinuousMap.const I x).norm_coe_le_norm s) hp
  · have hz : equation F ((x, 0), ContinuousMap.const I x) = 0 := by simp [equation]
    exact sub_eq_zero.mp (he.trans hz)

end CQL.AnalyticFlow
