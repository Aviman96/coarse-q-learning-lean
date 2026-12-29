module

public import CQL.PeriodRegion.RegularLimit
public import CQL.PeriodRegion.Expansion

/-!
# An analytic field with exactly one hyperbolic source

All arguments take place on the open domain. Simple connectivity will
give containment for the compact nonzero-label region and its boundary.
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter AnalyticFlow
open scoped Topology
variable {F : Plane → Plane} {D : Set Plane} {e x : Plane}

structure SourceField (D : Set Plane) (F : Plane → Plane) (e : Plane) : Prop where
  domain : IsOpen D
  simple : IsSimplyConnected D
  analytic : AnalyticOnNhd ℝ F D
  point : e ∈ D
  zero : F e = 0
  unique : ∀ x ∈ D, F x = 0 → x = e
  spectrum : ∀ z ∈ complexCharacteristicRoots (fderiv ℝ F e).toLinearMap, 0 < z.re

namespace SourceField
variable (h : SourceField D F e)
include h

theorem repeller : Nonempty (PlanarSource.Repeller F e) :=
  PlanarSource.repeller_of_source h.zero (h.analytic e h.point).differentiableAt h.spectrum

theorem regular (hx : x ∈ D) (hc : x ∈ closure (interior (returning D F))) : F x ≠ 0 := by
  intro he
  obtain ⟨R⟩ := h.repeller
  exact source_separated (D := D) R ((h.unique x hx he) ▸ hc)

theorem orbit_section (hx : x ∈ interior (returning D F)) :
    ∃ γ : ℝ → Plane, Entire D F γ ∧ γ 0 = x ∧ Nonempty (Section D F γ) := by
  have hr := interior_subset hx
  obtain ⟨γ,hγ,he,_,p,hp,hper⟩ := periodic_extension h.domain h.analytic hr
  have hd : F (γ 0) ≠ 0 := h.regular (hγ.mem (mem_range_self 0))
    (subset_closure (by rwa [he]))
  have hn : ∃ t s, γ t ≠ γ s := by
    by_contra! hconst
    have hc : γ = fun _ => γ 0 := funext (fun t => hconst t 0)
    have hz : HasDerivAt γ 0 0 := by
      rw [hc]
      exact hasDerivAt_const _ _
    exact hd ((hγ.derivative 0).unique hz)
  exact ⟨γ,hγ,he,section_exists h.domain h.analytic hγ hp hper hn⟩

end SourceField
end CQL.PeriodRegion
