module

public import CQL.Math.UniformIsolation
public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Extrema on two-sided germs in a forward invariant set

Equality invariance gives a preimage at time one. The corresponding
trajectory is differentiable at an interior time even if a semiflow
has only a right derivative at its initial time.
-/

@[expose] public section
noncomputable section
namespace CQL.Isolation
open Filter Set
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → E} {K : Set E}

theorem tangent_of_invariant {Φ : ℝ → E → E} (hinv : ∀ t ≥ 0, Φ t '' K = K)
    (hsol : ∀ x ∈ K, IsIntegralCurveOn (fun t => Φ t x) (fun _ => F) (Ici 0)) :
    TangentOn F K := by
  intro x hx
  obtain ⟨y,hy,he⟩ : x ∈ Φ 1 '' K := by rwa [hinv 1 zero_le_one]
  refine ⟨fun t => Φ (t+1) y, by simpa using he, ?_, ?_⟩
  · filter_upwards [Ioi_mem_nhds (show (-1:ℝ) < 0 from neg_one_lt_zero)] with t ht
    have h : 0 ≤ t + 1 := neg_le_iff_add_nonneg.mp (le_of_lt (show -1 < t from ht))
    rw [← hinv (t+1) h]
    exact mem_image_of_mem _ hy
  · apply HasDerivAt.comp_add_const (f := fun a => Φ a y) 0 1
    simpa only [zero_add,he] using
      (hsol y hy 1 zero_le_one).hasDerivAt (Ici_mem_nhds one_pos)

/-- Every value of the observable lies between two stationary values
of that coordinate. The ambient vector field may be nonzero there. -/
theorem TangentOn.range_bound (ht : TangentOn F K) (hk : IsCompact K)
    {f df : E → ℝ} (hc : ContinuousOn f K)
    (hd : ∀ x ∈ K, ∀ w : ℝ → E, w 0 = x → HasDerivAt w (F x) 0 →
      HasDerivAt (fun t => f (w t)) (df x) 0)
    {a b : ℝ} (hl : ∀ x ∈ K, df x = 0 → f x ∈ Icc a b) {z : E} (hz : z ∈ K) :
    f z ∈ Icc a b := by
  have he (x) (hx : x ∈ K) (he : IsExtrOn f K x) : f x ∈ Icc a b := by
    obtain ⟨w,hw,hm,hv⟩ := ht x hx
    have hs : MapsTo w {t | w t ∈ K} K := fun _ h => h
    exact hl x hx (((he.comp_of_mapsTo hs hw).isLocalExtr hm).hasDerivAt_eq_zero
      (hd x hx w hw hv))
  obtain ⟨l,hl',hmin⟩ := hk.exists_isMinOn ⟨z,hz⟩ hc
  obtain ⟨u,hu,hmax⟩ := hk.exists_isMaxOn ⟨z,hz⟩ hc
  exact ⟨(he l hl' (.inl hmin)).1.trans (hmin hz),
    (hmax hz).trans (he u hu (.inr hmax)).2⟩

end CQL.Isolation
