module

public import CQL.PeriodRegion.Increment
public import CQL.AnalyticFlow.Planar
public import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Solutions on the open domain and periodicity

Reverse and concatenate actual solution segments in the domain.
A return by an entire solution yields a period by uniqueness.
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter AnalyticFlow
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {D : Set E} {F : E → E} {γ : ℝ → E} {x y : E} {s t : ℝ}

omit [CompleteSpace E] in
theorem backwards (hr : Reaches D F x t y) : Reaches D F y (-t) x := by
  obtain ⟨f,rfl,rfl,hm,hd⟩ := hr
  rw [uIcc_comm] at hm hd
  simpa only [zero_sub] using reaches_of_curve hm hd

structure Entire (D : Set E) (F : E → E) (γ : ℝ → E) : Prop where
  mem : range γ ⊆ D
  curve : IsIntegralCurveOn γ (fun _ => F) univ

namespace Entire
variable (h : Entire D F γ)
include h
omit [CompleteSpace E] in
theorem segment (s t : ℝ) : Reaches D F (γ s) (t-s) (γ t) :=
  reaches_of_curve (fun r _ => h.mem (mem_range_self r)) (h.curve.mono (subset_univ _))

omit [CompleteSpace E] in
theorem run (s t : ℝ) : Reaches D F (γ s) t (γ (s+t)) := by
  simpa only [add_sub_cancel_left] using h.segment s (s+t)

omit [CompleteSpace E] in
theorem derivative (s : ℝ) : HasDerivAt γ (F (γ s)) s :=
  hasDerivWithinAt_univ.mp (h.curve s (mem_univ _))

omit [CompleteSpace E] in
theorem continuous : Continuous γ := continuous_iff_continuousAt.mpr fun s =>
  (h.derivative s).continuousAt

theorem stays (hF : AnalyticOnNhd ℝ F D)
    (hx : x ∈ range γ) (hr : Reaches D F x t y) : y ∈ range γ := by
  obtain ⟨s,rfl⟩ := hx
  exact ⟨s+t,(h.run s t).unique hF hr⟩

theorem same_orbit (hF : AnalyticOnNhd ℝ F D) (hr : Reaches D F x t y) :
    x ∈ range γ ↔ y ∈ range γ :=
  ⟨fun hx => h.stays hF hx hr,fun hy => h.stays hF hy (backwards hr)⟩

theorem periodic_of_return (hF : AnalyticOnNhd ℝ F D) (hr : Reaches D F (γ 0) t (γ 0)) :
    Function.Periodic γ t := by
  intro s
  have he (r : ℝ) : Reaches D F (γ 0) r (γ r) := by simpa using h.run 0 r
  exact (he (s+t)).unique hF (by rw [add_comm]; exact hr.add hF (he s))

end Entire

theorem period_image {Y : Type*} {f : ℝ → Y} {p : ℝ} (ht : 0 < p)
    (hp : Function.Periodic f p) (a : ℝ) : range f ⊆ f '' Icc a (a+p) := by
  rintro _ ⟨t,rfl⟩
  exact ⟨_,Ico_subset_Icc_self (sub_toIcoDiv_zsmul_mem_Ico ht a t),hp.sub_zsmul_eq _⟩

end CQL.PeriodRegion
