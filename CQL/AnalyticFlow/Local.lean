module

public import CQL.AnalyticFlow.Segments
public import CQL.AnalyticFlow.PathEquation
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Analytic autonomous flow near zero time

Recover actual trajectories by undoing the time rescaling of the common
integral equation. No uniform bounds on the vector field outside the given
open domain are required.
-/

@[expose] public section
noncomputable section

namespace CQL.AnalyticFlow

open Set Filter
open scoped unitInterval Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {D : Set E} {F : E → E} {x : E} {t : ℝ}

/-- The endpoint of a path satisfying the scaled equation is reached by an
integral curve in the original time variable. -/
theorem reaches_of_path (hF : AnalyticOnNhd ℝ F D) {u : C(I, E)}
    (hm : ∀ s : I, u s ∈ D)
    (hu : u = ContinuousMap.const I x + t • primitive (postcomp F u)) :
    Reaches D F x t (u 1) := by
  by_cases ht : t = 0
  · subst t
    simp only [zero_smul, add_zero] at hu
    subst u
    exact Reaches.zero F (hm 0)
  let v := postcomp F u
  let G (r : ℝ) := x + t • ∫ a in (0 : ℝ)..r, extendPath v a
  have hc : Continuous (F ∘ u) := hF.continuousOn.comp_continuous u.continuous hm
  have hg (r : ℝ) (hr : r ∈ I) : G r = u ⟨r, hr⟩ :=
    congrArg (fun w : C(I, E) => w ⟨r, hr⟩) hu.symm
  have hd (r : ℝ) (hr : r ∈ I) : HasDerivAt G (t • F (G r)) r := by
    have he : extendPath v r = F (G r) := by
      rw [hg r hr, ← postcomp_apply hc]
      exact extendPath_coe v ⟨r, hr⟩
    rw [← he]
    exact ((hasDerivAt_primitive v r).const_smul t).const_add x
  have hs : MapsTo (fun s => s * t⁻¹) (uIcc 0 t) I := by
    intro s h
    have hi := mem_image_of_mem (fun a : ℝ => a * t⁻¹) h
    rwa [image_mul_const_uIcc, zero_mul, mul_inv_cancel₀ ht, uIcc_of_le zero_le_one] at hi
  refine ⟨G ∘ (· * t⁻¹), ?_, ?_, ?_, ?_⟩
  · simp [G]
  · rw [Function.comp_apply, mul_inv_cancel₀ ht]
    exact hg 1 (by exact (1 : I).property)
  · intro s h
    rw [Function.comp_apply, hg _ (hs h)]
    exact hm _
  · intro s h
    have hh := (hd _ (hs h)).scomp s (hasDerivAt_mul_const t⁻¹)
    rw [inv_smul_smul₀ ht] at hh
    exact hh.hasDerivWithinAt

/-- At each point of the open field domain there is a joint neighborhood
of initial states and signed durations where the canonical flow exists and
is real analytic. -/
theorem local_flow (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D) (hx : x ∈ D) :
    ∀ᶠ p in 𝓝 (x, (0 : ℝ)), p ∈ domain D F ∧ AnalyticAt ℝ (flow D F) p := by
  obtain ⟨u, _, ha, he⟩ := analytic_paths hD hx (hF x hx)
  let P (p : E × ℝ) := u p 1
  have hp : AnalyticAt ℝ P (x, 0) :=
    ((ContinuousMap.evalCLM ℝ (1 : I) (M := E)).analyticAt _).comp ha
  have hr : ∀ᶠ p in 𝓝 (x, (0 : ℝ)), Reaches D F p.1 p.2 (P p) := by
    filter_upwards [he] with p h
    exact reaches_of_path hF h.1 h.2
  have hflow : AnalyticAt ℝ (flow D F) (x, 0) :=
    hp.congr (hr.mono fun _ h => (h.flow_eq hF).symm)
  exact (hr.mono fun _ h => h.mem_domain).and hflow.eventually_analyticAt

end CQL.AnalyticFlow
