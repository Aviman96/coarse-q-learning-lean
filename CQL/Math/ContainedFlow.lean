module

public import CQL.Math.CompactSemiflow
public import CQL.Math.CompactContinuation
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Compact containment for a field cut off near infinity

A solution cannot meet a stationary point at positive time unless it
already started there. Apply the left-hand uniqueness theorem on the
compact image of that solution, without a global Lipschitz bound.
-/

@[expose] public section
noncomputable section
namespace CQL.PlanarReturn
open Set CQL.Persistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → E} {u : ℝ → E} {b : ℝ}

theorem stationary_preimage (hf : ContDiff ℝ 1 F) (hb : 0 ≤ b)
    (hu : IsIntegralCurveOn u (fun _ => F) (Icc 0 b)) (hz : F (u b) = 0) : u 0 = u b := by
  let K := u '' Icc 0 b
  have hk : IsCompact K := isCompact_Icc.image_of_continuousOn hu.continuousOn
  obtain ⟨L,hL⟩ := lipschitz hk (F := F) (fun _ _ => hf.contDiffAt)
  have he : EqOn u (fun _ => u b) (Icc 0 b) := by
    refine ODE_solution_unique_of_mem_Icc_left (v := fun _ => F) (s := fun _ => K)
      (fun _ _ => hL) hu.continuousOn ?_ ?_ continuousOn_const ?_ ?_ rfl
    · intro t ht
      exact (hu t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem ht)
    · exact fun _ ht => mem_image_of_mem u (Ioc_subset_Icc_self ht)
    · intro t _
      rw [hz]
      exact (hasDerivAt_const t (u b)).hasDerivWithinAt
    · exact fun _ _ => mem_image_of_mem u (right_mem_Icc.mpr hb)
  exact he (left_mem_Icc.mpr hb)

/-- Forward solutions on any compact set off which the field vanishes.
The compact set need not be connected or have smooth boundary. -/
theorem forward_of_cutoff [CompleteSpace E] {D : Set E} (hD : IsCompact D)
    (hf : ContDiff ℝ 1 F) (hz : ∀ x ∉ D, F x = 0) :
    ∃ Φ : ℝ → E → E, Forward D F Φ := by
  have htrap (x) (hx : x ∈ D) (b : ℝ) (_ : 0 ≤ b) (u : ℝ → E) (hu : u 0 = x)
      (h : IsIntegralCurveOn u (fun _ => F) (Icc 0 b)) : MapsTo u (Icc 0 b) D := by
    intro t ht
    by_contra hm
    have he := stationary_preimage hf ht.1 (h.mono (Icc_subset_Icc_right ht.2)) (hz _ hm)
    exact hm (he ▸ (hu.symm ▸ hx : u 0 ∈ D))
  have sol (x : E) : ∃ u : ℝ → E, x ∈ D → u 0 = x ∧ Solution D F u := by
    by_cases hx : x ∈ D
    · obtain ⟨u,h0,h,-⟩ := exists_unique_forward_of_compact F D x hD hx
        (fun _ _ => hf.contDiffAt) (htrap x hx)
      exact ⟨u,fun _ => ⟨h0,fun t ht => htrap x hx t ht u h0 (h.mono Icc_subset_Ici_self)
        (right_mem_Icc.mpr ht),h⟩⟩
    · exact ⟨fun _ => x,fun hm => (hx hm).elim⟩
  choose v hv using sol
  exact ⟨fun t x => v x t,fun x hx => (hv x hx).1,fun x hx => (hv x hx).2⟩

end CQL.PlanarReturn
