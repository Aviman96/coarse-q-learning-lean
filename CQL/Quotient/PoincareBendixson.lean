module

public import CQL.Quotient.SectionLimits
public import CQL.Quotient.ReturnLimit
public import CQL.Quotient.CompactHistory

/-!
# Poincaré–Bendixson for a compact forward orbit

December 24, E.5, p. 102, lines 5764–5770. Given one unit of
invariant history at each limit point, a regular omega-limit in the
plane is exactly the range of a nonconstant periodic integral curve.
The history follows for the quotient from the complete normalized
forward flow by projection. We also derive the local C¹ version below
from compact containment alone, without any recurrence assumption.
-/

@[expose] public section

noncomputable section

open Set Filter CQL.Persistence
open scoped Topology

namespace CQL.PlanarLimit

variable {F : Plane → Plane} {D : Set Plane} {γ : ℝ → Plane}

/-- Regular compact omega-limits in the plane. The history supplies
orbits remaining in the limit set in a window about any of its points. -/
theorem periodic_limit (hf : ContDiff ℝ 1 F) (hD : IsCompact D) (hγ : Solution D F γ)
    (hreg : ∀ q ∈ realTimeLimits γ, F q ≠ 0)
    (hhist : ∀ q ∈ realTimeLimits γ, ∃ v, IsIntegralCurveOn v (fun _ => F) (Ici 0) ∧
      v 1 = q ∧ MapsTo v (Ici 0) (realTimeLimits γ)) :
    ∃ η : ℝ → Plane, ∃ T > (0 : ℝ), (∀ t, HasDerivAt η (F (η t)) t) ∧
      Function.Periodic η T ∧ (∃ t s, η t ≠ η s) ∧ realTimeLimits γ = range η := by
  let K := realTimeLimits γ
  have he : ∀ᶠ t in atTop, γ t ∈ D :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ ht => hγ.mem ht
  have hK : IsCompact K := isCompact_realTimeLimits hD he
  have hc : IsConnected K := isConnected_realTimeLimits hD he hγ.curve.continuousOn
  suffices hh : ∃ η : ℝ → Plane, ∃ T > (0 : ℝ), (∀ t, HasDerivAt η (F (η t)) t) ∧
      Function.Periodic η T ∧ K = range η by
    obtain ⟨η,T,hT,hd,hper,hEq⟩ := hh
    exact ⟨η,T,hT,hd,hper,nonconstant_of_regular hd (by rw [← hEq]; exact hreg),hEq⟩
  by_cases hi : InjOn γ (Ioi 0)
  · obtain ⟨p,hp⟩ := hc.1
    obtain ⟨v,hv,_,hm⟩ := hhist p hp
    have hv' : Solution K F v := ⟨hm,hv⟩
    have he' : ∀ᶠ t in atTop, v t ∈ K :=
      (eventually_ge_atTop (0 : ℝ)).mono fun _ ht => hm ht
    obtain ⟨q,hq⟩ := realTimeLimits_nonempty hK he'
    have hsub := realTimeLimits_subset hK.isClosed he'
    have hqK := hsub hq
    obtain ⟨S⟩ := transversal_of_ne hf.continuous (hreg q hqK)
    obtain ⟨a,ha,h₁,_⟩ := S.late_contact hf.continuous hK hv' hq S.center 0 zero_lt_one
    obtain ⟨b,hb,h₂,_⟩ := S.late_contact hf.continuous hK hv' hq S.center a zero_lt_one
    have eq : v b = v a :=
      (S.unique_hit hf.continuous hD hγ hi hqK (hm (ha.trans hb).le) h₂).trans
        (S.unique_hit hf.continuous hD hγ hi hqK (hm ha.le) h₁).symm
    obtain ⟨η,T,hT,hd,hper,hEq⟩ := return_limit hf hK hv' ha.le hb eq
    have hmη : range η ⊆ K := by rw [← hEq]; exact hsub
    have hcη : Continuous η := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
    refine ⟨η,T,hT,hd,hper,connected_eq_orbit hc
      (hper.compact_of_continuous hT.ne' hcη).isClosed hmη ?_⟩
    intro x hx
    obtain ⟨R⟩ := transversal_of_ne hf.continuous (hreg x (hmη hx))
    obtain ⟨U,hU,hcross⟩ := R.crossing hf.continuous hK R.center zero_lt_one
    refine ⟨U,hU,?_⟩
    intro y hy hyU
    obtain ⟨w,hw,hw1,hwm⟩ := hhist y hy
    have hw' : Solution K F w := ⟨hwm,hw⟩
    obtain ⟨t,ht,hit,_⟩ := hcross w hw' 1 le_rfl (by rwa [hw1])
    have ht' : t ∈ Ioo (0 : ℝ) 2 := by norm_num at ht; exact ht
    have hitEq := R.unique_hit hf.continuous hD hγ hi (hmη hx) (hwm ht'.1.le) hit
    rw [← hw1]
    exact mem_orbit_of_hit hf hK hw' hd hmη ht' (by rwa [hitEq])
  · unfold InjOn at hi
    push Not at hi
    obtain ⟨a,ha,b,hb,he,hne⟩ := hi
    rcases lt_or_gt_of_ne hne with h | h
    · exact return_limit hf hD hγ (le_of_lt ha) h he.symm
    · exact return_limit hf hD hγ (le_of_lt hb) h he

/-- Poincaré–Bendixson for a forward orbit contained in a compact
part of the C¹ domain. No global existence for other initial values
or invariance of the containing compact set is required. -/
theorem poincare_bendixson (hf : ∀ x ∈ D, ContDiffAt ℝ 1 F x) (hD : IsCompact D)
    (hγ : Solution D F γ) (hreg : ∀ q ∈ realTimeLimits γ, F q ≠ 0) :
    ∃ η : ℝ → Plane, ∃ T > (0 : ℝ), (∀ t, HasDerivAt η (F (η t)) t) ∧
      Function.Periodic η T ∧ (∃ t s, η t ≠ η s) ∧ realTimeLimits γ = range η := by
  obtain ⟨_,G,_,_,hG,hEq,_⟩ := compact_extension hD hf
  have he : ∀ᶠ t in atTop, γ t ∈ D :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ ht => hγ.mem ht
  have hsub := realTimeLimits_subset hD.isClosed he
  have hu : Solution D G γ := by
    refine ⟨hγ.mem,?_⟩
    intro t ht
    change HasDerivWithinAt γ (G (γ t)) (Ici 0) t
    rw [hEq (hγ.mem ht)]
    exact hγ.curve t ht
  have hz : ∀ q ∈ realTimeLimits γ, G q ≠ 0 := by
    intro q hq
    rw [hEq (hsub hq)]
    exact hreg q hq
  have hhist (q) (hq : q ∈ realTimeLimits γ) :
      ∃ v, IsIntegralCurveOn v (fun _ => G) (Ici 0) ∧ v 1 = q ∧
        MapsTo v (Ici 0) (realTimeLimits γ) := by
    obtain ⟨v,hv,heq,hm⟩ := compact_history hD hf hγ q hq zero_le_one
    refine ⟨v,?_,heq,hm⟩
    intro t ht
    change HasDerivWithinAt v (G (v t)) (Ici 0) t
    rw [hEq (hsub (hm ht))]
    exact hv t ht
  obtain ⟨η,T,hT,hd,hper,hn,hr⟩ := periodic_limit hG hD hu hz hhist
  refine ⟨η,T,hT,?_,hper,hn,hr⟩
  intro t
  rw [← hEq (hsub (show η t ∈ realTimeLimits γ by rw [hr]; exact mem_range_self t))]
  exact hd t

end CQL.PlanarLimit
