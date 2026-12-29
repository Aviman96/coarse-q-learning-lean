module

public import CQL.PeriodRegion.Continuation
public import CQL.PeriodRegion.PeriodicPoints
public import CQL.Quotient.PoincareBendixson

/-!
# Compact regular parts of the closure of the returning interior

On a compact saturated set of regular points, every positive orbit has
a periodic omega-limit. If the set is in the closure of the interior of
the returning set, the limiting orbit lies in that interior. Openness
and finite-time transport then put the original point in it as well.
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter AnalyticFlow Persistence
open scoped Topology
variable {F : Plane → Plane} {D K : Set Plane} {x : Plane}

theorem regular_limit (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (hk : IsCompact K) (hs : K ⊆ D) (ha : Saturated D F K)
    (hr : ∀ z ∈ K, F z ≠ 0) (hx : x ∈ K) :
    ∃ γ : ℝ → Plane, ∃ p > (0:ℝ), Entire D F γ ∧ Function.Periodic γ p ∧
      (∃ t s, γ t ≠ γ s) ∧ range γ ⊆ K ∧
      realTimeLimits (fun t => flow D F (x,t)) = range γ := by
  have hh := ha.forward_solution hD hF hk hs hx
  have hm : realTimeLimits (fun t => flow D F (x,t)) ⊆ K :=
    realTimeLimits_subset hk.isClosed ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => hh.mem ht)
  obtain ⟨γ,p,hp,hd,hper,hn,he⟩ := PlanarLimit.poincare_bendixson
    (fun z hz => (hF z (hs hz)).contDiffAt) hk hh (fun z hz => hr z (hm hz))
  rw [he] at hm
  exact ⟨γ,p,hp,⟨hm.trans hs,fun t _ => (hd t).hasDerivWithinAt⟩,hper,hn,hm,he⟩

theorem interior_of_regular_closure (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (hk : IsCompact K) (hs : K ⊆ D) (ha : Saturated D F K)
    (hr : ∀ z ∈ K, F z ≠ 0) (hc : K ⊆ closure (interior (returning D F))) :
    K ⊆ interior (returning D F) := by
  intro x hx
  obtain ⟨γ,p,hp,h,hper,hn,hm,he⟩ := regular_limit hD hF hk hs ha hr hx
  have hi := periodic_interior hD hF h hp hper hn (mem_range_self 0)
    (hc (hm (mem_range_self 0)))
  have ht : γ 0 ∈ realTimeLimits (fun t => flow D F (x,t)) := by
    rw [he]
    exact mem_range_self 0
  obtain ⟨t,ht,he⟩ := ht
  obtain ⟨n,h₁,h₂⟩ := ((ht.eventually (eventually_ge_atTop (0:ℝ))).and
    (he.eventually (isOpen_interior.eventually_mem (hi (mem_range_self 0))))).exists
  have hh := reaches_flow (ha.forward hD hF hk hs hx h₁)
  exact (returning_saturated hF).interior hD hF (backwards hh) h₂

end CQL.PeriodRegion
