module

public import CQL.JointCycle.Orbit

/-!
# All joint starts and the global stable set

The excluded initial states are exactly those with forward convergence
to the equilibrium. We use the actual joint flow on its domain, without
a restriction to the affine plane or its attracting neighborhood.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}
  {K : Set Joint} {w γ : ℝ → Joint} {z : Joint} {p : ℝ → ℝ × ℝ}

def jointStableSet (θ : Θ) (β : Sensitivity) (V : Valuation Classes) : Set Joint :=
  {z ∈ jointStateDomain Classes | Tendsto (fun t => jointFlow θ.tree β t z)
    atTop (𝓝 (V,propensity θ.tree β V))}

theorem stable_iff (hw : IsJointTrajectoryOn θ.tree β w (Ici 0)) :
    w 0 ∈ jointStableSet θ β V ↔ Tendsto w atTop (𝓝 (V,propensity θ.tree β V)) := by
  have hd := hw.1 (show (0:ℝ) ∈ Ici 0 from le_rfl)
  have he := jointFlow_unique θ.tree β hd rfl hw
  have hh : w =ᶠ[atTop] (fun t => jointFlow θ.tree β t (w 0)) :=
    (eventually_ge_atTop (0:ℝ)).mono fun _ ht => he ht
  exact ⟨fun h => h.2.congr' hh.symm,fun h => ⟨hd,h.congr' hh⟩⟩

theorem limits_iff_stable (hw : IsJointTrajectoryOn θ.tree β w (Ici 0)) :
    realTimeLimits w = {(V,propensity θ.tree β V)} ↔ w 0 ∈ jointStableSet θ β V := by
  rw [stable_iff hw]
  refine ⟨hw.tendsto_of_realTimeLimits_eq_singleton,?_⟩
  intro hlim
  have hs : realTimeLimits w ⊆ {(V,propensity θ.tree β V)} := by
    rintro x ⟨t,ht,hl⟩
    exact tendsto_nhds_unique hl (hlim.comp ht)
  obtain ⟨x,hx⟩ := hw.isJointChainSet.nonempty
  have he := hs hx
  exact Subset.antisymm hs (singleton_subset_iff.mpr ((mem_singleton_iff.mp he) ▸ hx))

theorem SourceData.off_plane (h : SourceData θ β V)
    (hw : IsJointTrajectoryOn θ.tree β w (Ici 0))
    (hn : w 0 ∉ jointStableSet θ β V) :
    ∃ p T, LiftedCycle θ β (realTimeLimits w) p T ∧
      realTimeLimits (θ.project ∘ w) = range p := by
  obtain ⟨p,T,hp⟩ := (h.chain_classification hw.isJointChainSet).resolve_left
    (mt (limits_iff_stable hw).mp hn)
  refine ⟨p,T,hp,?_⟩
  rw [projected_limits hw,hp.image,← range_comp]
  exact congrArg range (funext fun s => θ.project_reconstruct (p s))

theorem SourceData.full_joint (h : SourceData θ β V)
    (hw : IsJointTrajectoryOn θ.tree β w (Ici 0))
    (hn : ¬ Tendsto w atTop (𝓝 (V,propensity θ.tree β V))) :
    JointImage θ β (realTimeLimits w) := by
  obtain ⟨_,_,hp,_⟩ := h.off_plane hw (mt (stable_iff hw).mp hn)
  exact hp.joint

end CQL.Cycling.Robust
