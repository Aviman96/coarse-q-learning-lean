module

public import CQL.Dynamics.TwoMenuBarrier
public import CQL.Dynamics.TwoMenuConvergence
public import CQL.Dynamics.JointAPTLimits
import CQL.Dynamics.CompactContainment

/-!
# Point convergence of both flows under the two-menu bound

December C.6, lines 3982–4100, physical pp. 77–78.
All forward solutions start in the actual model domain. Compact
containment for joint paths retains the mass-one constraint.
-/

@[expose] public section
open Set Filter
open scoped Topology
namespace CQL
variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {β : Sensitivity} {z : ℝ → Valuation S × Valuation S}

namespace IsJointTrajectoryOn

theorem compact_containment (hz : IsJointTrajectoryOn T β z (Ici 0)) :
    ∃ K : Set (Valuation S × Valuation S), IsCompact K ∧ K ⊆ jointStateDomain S ∧
      MapsTo z (Ici 0) K := by
  obtain ⟨K,hK,_,hpos,htrap⟩ :=
    exists_compact_joint_trapping_set T β (z 0).1 ⟨(z 0).2,(hz.1 (show (0 : ℝ) ∈ Ici 0 from le_rfl)).2⟩
  let L : Set (Valuation S × Valuation S) := {w | ∑ i, w.2 i = 1}
  have hc : IsClosed L := isClosed_eq (by fun_prop) continuous_const
  refine ⟨K ∩ L,hK.inter_right hc,?_,?_⟩
  · intro w hw
    exact ⟨mem_univ _,mem_positiveFrequencyDomain.mp (hpos hw.1).2,hw.2⟩
  · intro t ht
    exact ⟨htrap t z rfl (hz.2.mono Icc_subset_Ici_self) (right_mem_Icc.mpr ht),
      (hz.1 ht).2.2⟩

theorem isJointChainSet (hz : IsJointTrajectoryOn T β z (Ici 0)) :
    IsJointChainSet T β (realTimeLimits z) := by
  obtain ⟨K,hK,hd,hm⟩ := hz.compact_containment
  have he : ∀ᶠ t in atTop, z t ∈ K :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ ht => hm ht
  have track : TracksAllWindows (jointFlow T β) z := by
    intro _ _ ε hε
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    intro s hs
    have ha := hz.1 (show (0 : ℝ) ∈ Ici 0 from le_rfl)
    have h := jointFlow_unique T β ha rfl hz
    rw [h (show t + s ∈ Ici 0 from add_nonneg ht hs.1), h ht, add_comm]
    simpa only [jointFlow_add T β ha hs.1 ht, dist_self] using hε
  obtain ⟨hn,hc,_,hsub,hi,hchain⟩ :=
    jointFlow_compact_limit_properties T β hK hd he hz.2.continuousOn track
  exact ⟨hn,hc,hsub,hi,hchain⟩

theorem tendsto_of_realTimeLimits_eq_singleton (hz : IsJointTrajectoryOn T β z (Ici 0))
    {p : Valuation S × Valuation S} (he : realTimeLimits z = {p}) : Tendsto z atTop (𝓝 p) := by
  obtain ⟨K,hK,_,hm⟩ := hz.compact_containment
  have ht := tendsto_nhdsSet_realTimeLimits (Z := z) hK
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht => hm ht)
  rwa [he, nhdsSet_singleton] at ht

theorem tendsto_twoMenus (hz : IsJointTrajectoryOn T β z (Ici 0)) (h : T.support.menus.card ≤ 2) :
    ∃ p, IsSVE T β p ∧ Tendsto z atTop (𝓝 (p,propensity T β p)) := by
  obtain ⟨p,hp,he⟩ := hz.isJointChainSet.eq_singleton_of_twoMenus h
  exact ⟨p,hp,hz.tendsto_of_realTimeLimits_eq_singleton he⟩

end IsJointTrajectoryOn

/-- Each starting point admits solutions, and every such solution
converges. This does not impose a common equilibrium on all starts. -/
theorem twoMenus_pointConvergent (T : ReducedTree S) (β : Sensitivity)
    (h : T.support.menus.card ≤ 2) : PointConvergent T β :=
  pointConvergent_of_trajectories (fun _ hv => hv.tendsto_twoMenus h)
    (fun _ hz => hz.tendsto_twoMenus h)

end CQL
