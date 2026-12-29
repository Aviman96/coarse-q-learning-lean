module

public import CQL.Dynamics.NormalizedChainSets
import CQL.Math.APTInternalChains
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.Gronwall

/-! December 24, Appendix A.2 and C.6, physical p. 77.
A forward normalized solution stays in its compact valuation box and
tracks the normalized flow with zero error. Thus its real-time limit
set has all the properties required by the normalized chain argument. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace CQL
variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (β : Sensitivity)

/-- Joint continuity in time and initial valuation on any forward
invariant compact set of normalized initial conditions. -/
theorem normalizedFlow_continuousOn_of_mapsTo {K : Set (Valuation S)}
    (hK : IsCompact K) (hm : ∀ t ≥ 0, MapsTo (normalizedFlow T β t) K K) :
    ContinuousOn (fun z : ℝ × Valuation S => normalizedFlow T β z.1 z.2) (Ici 0 ×ˢ K) := by
  have hloc : LocallyLipschitzOn K (normalizedDrift T β) := by
    intro y _
    have hd : ContDiffAt ℝ 1 (normalizedDrift T β) y :=
      (contDiff_normalizedDrift T β).contDiffAt.of_le (by simp)
    obtain ⟨L, U, hU, hL⟩ := hd.exists_lipschitzOnWith
    exact ⟨L, U, mem_nhdsWithin_of_mem_nhds hU, hL⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  have bound (p) (hp : p ∈ K) (q) (hq : q ∈ K) (t : ℝ) (ht : 0 ≤ t) :
      dist (normalizedFlow T β t p) (normalizedFlow T β t q) ≤ dist p q * Real.exp (L*t) := by
    have curve (v : Valuation S) : IsIntegralCurveOn (fun s => normalizedFlow T β s v)
        (fun _ => normalizedDrift T β) (Icc 0 t) :=
      (normalizedFlow_trajectory T β v).mono Icc_subset_Ici_self
    have h := dist_le_of_trajectories_ODE_of_mem (v := fun _ => normalizedDrift T β)
      (s := fun _ => K) (fun _ _ => hL) (curve p).continuousOn
      (fun a ha => (curve p a (Ico_subset_Icc_self ha)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ha)) (fun s hs => hm s hs.1 hp) (curve q).continuousOn
      (fun a ha => (curve q a (Ico_subset_Icc_self ha)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ha)) (fun s hs => hm s hs.1 hq)
      (δ := dist p q) (by simp only [normalizedFlow_zero, le_refl]) t ⟨ht, le_rfl⟩
    simpa only [sub_zero] using h
  rintro ⟨t, p⟩ ⟨ht, hp⟩
  let g := fun z : ℝ × Valuation S => dist z.2 p * Real.exp (L*z.1) +
    dist (normalizedFlow T β z.1 p) (normalizedFlow T β t p)
  have hc : ContinuousWithinAt (fun z : ℝ × Valuation S => normalizedFlow T β z.1 p)
      (Ici 0 ×ˢ K) (t, p) :=
    ((normalizedFlow_trajectory T β p).continuousOn t ht).comp continuousWithinAt_fst
      (fun _ hz => hz.1)
  have hg : ContinuousWithinAt g (Ici 0 ×ˢ K) (t, p) := by
    apply ContinuousWithinAt.add _ (hc.dist continuousWithinAt_const)
    fun_prop
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (show Tendsto g _ (𝓝 0) by simpa only [g, dist_self, zero_mul, add_zero] using hg.tendsto)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (dist_triangle _ (normalizedFlow T β z.1 p) _).trans
    (add_le_add_left (bound z.2 hz.2 p hp z.1 hz.1) _)

namespace IsNormalizedTrajectoryOn
variable {T β} {v : ℝ → Valuation S}

private theorem eventually_mem_box (hv : IsNormalizedTrajectoryOn T β v (Ici 0)) :
    ∀ᶠ t in atTop, v t ∈ valuationTrappingBox T (v 0) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact mapsTo_valuationTrappingBox (T := T) (β := β) (hv.mono Icc_subset_Ici_self)
    (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)

/-- No condition on the support or initial valuation is needed for
compactness, equality invariance and internal chain transitivity. -/
theorem isNormalizedChainSet (hv : IsNormalizedTrajectoryOn T β v (Ici 0)) :
    IsNormalizedChainSet T β (realTimeLimits v) := by
  let K := valuationTrappingBox T (v 0)
  have hK : IsCompact K := isCompact_valuationTrappingBox T _
  have hm (t : ℝ) (ht : 0 ≤ t) : MapsTo (normalizedFlow T β t) K K := by
    intro p hp
    have hb := mapsTo_valuationTrappingBox (T := T) (β := β)
      ((normalizedFlow_trajectory T β p).mono Icc_subset_Ici_self)
      (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
    rw [normalizedFlow_zero] at hb
    exact ⟨fun i => (le_min (hp.1 i) (min_le_right _ _)).trans (hb.1 i),
      fun i => (hb.2 i).trans (max_le (hp.2 i) (le_max_right _ _))⟩
  have track : TracksAllWindows (normalizedFlow T β) v := by
    intro _ _ ε hε
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    intro s hs
    have he := normalizedFlow_unique T β (p := v 0) rfl hv
    rw [he (show t + s ∈ Ici 0 from add_nonneg ht hs.1), he ht, add_comm]
    simpa only [normalizedFlow_add T β _ hs.1 ht, dist_self] using hε
  obtain ⟨hne, hc, _, _, hinv, hchain⟩ := track.compact_limit_properties hK
    hv.eventually_mem_box hv.continuousOn (fun _ =>
      (normalizedFlow_continuousOn_of_mapsTo T β hK hm).mono
        (Set.prod_mono Icc_subset_Ici_self (Set.Subset.refl _)))
  exact ⟨hne, hc, hinv, hchain⟩

theorem tendsto_of_realTimeLimits_eq_singleton (hv : IsNormalizedTrajectoryOn T β v (Ici 0))
    {p : Valuation S} (he : realTimeLimits v = {p}) : Tendsto v atTop (𝓝 p) := by
  have ht := tendsto_nhdsSet_realTimeLimits (isCompact_valuationTrappingBox T (v 0))
    hv.eventually_mem_box
  rwa [he, nhdsSet_singleton] at ht

end IsNormalizedTrajectoryOn
end CQL
