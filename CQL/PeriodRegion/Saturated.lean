module

public import CQL.PeriodRegion.Orbit

/-!
# Saturation under finite solution segments in an open domain
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter AnalyticFlow
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {D A U : Set E} {F : E → E} {x y : E} {t : ℝ}

def Saturated (D : Set E) (F : E → E) (A : Set E) : Prop :=
  ∀ ⦃x t y⦄, Reaches D F x t y → x ∈ A → y ∈ A

theorem returning_saturated (hF : AnalyticOnNhd ℝ F D) : Saturated D F (returning D F) :=
  fun _ _ _ hr => transfer hF hr

theorem near_end (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (hr : Reaches D F x t y) (hu : U ∈ 𝓝 y) :
    ∀ᶠ z in 𝓝 x, ∃ w ∈ U, Reaches D F z t w := by
  have hc : ContinuousAt (fun z : E => (z,t)) x := continuousAt_id.prodMk continuousAt_const
  have hf := (analyticOnNhd_flow hD hF _ hr.mem_domain).continuousAt
  have he := hr.flow_eq hF
  rw [← he] at hu
  filter_upwards [hc.eventually ((isOpen_domain hD hF).eventually_mem hr.mem_domain),
    (hc.eventually (hf.eventually (show ∀ᶠ w in 𝓝 (flow D F (x,t)), w ∈ U from hu)))] with z hz hw
  exact ⟨_,hw,reaches_flow hz⟩

theorem Saturated.interior (h : Saturated D F A) (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D) :
    Saturated D F (interior A) := by
  intro x t y hr hx
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [near_end hD hF (backwards hr) (mem_interior_iff_mem_nhds.mp hx)] with z hz
  obtain ⟨w,hw,hh⟩ := hz
  exact h (backwards hh) hw

theorem Saturated.closure (h : Saturated D F A) (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D) :
    Saturated D F (closure A) := by
  intro x t y hr hx
  rw [mem_closure_iff_nhds] at hx ⊢
  intro U hu
  obtain ⟨z,⟨w,hw,hh⟩,hz⟩ := hx _ (near_end hD hF hr hu)
  exact ⟨w,hw,h hh hz⟩

end CQL.PeriodRegion
