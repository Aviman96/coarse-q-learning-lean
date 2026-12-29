module

public import CQL.JointCycle.Sufficient
import Mathlib.Analysis.Convex.Contractible

/-!
# Nonstationary planar limits and both full dynamics

The centered thresholds are pointwise above eight. In the robust
case the two dynamics use the same neighborhood and the same finite
threshold. Every claim uses the complete omega-limit image.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}
  {K : Set Joint} {w γ : ℝ → Joint} {z : Joint} {p : ℝ → ℝ × ℝ}

theorem SourceData.quotient_field (h : SourceData θ β V) :
    PeriodRegion.SourceField univ (θ.gapField β) (gaps V) := by
  have hc : Convex ℝ (univ : Set (ℝ × ℝ)) := convex_univ
  have : ContractibleSpace (univ : Set (ℝ × ℝ)) := hc.contractibleSpace univ_nonempty
  refine ⟨isOpen_univ,inferInstanceAs (SimplyConnectedSpace (univ : Set (ℝ × ℝ))),
    θ.analyticOnNhd_gapField β,mem_univ _,((θ.sve_iff_gap_zero β V).mp h.equilibrium).1,
    fun g _ => (θ.unique_gap_zero h.equilibrium h.unique g).mp,?_⟩
  rw [θ.gap_roots h.equilibrium]
  exact h.positive

/-- The uniform deterministic conclusions, with the projected fields and
the compact invariant-set theorem available to the stochastic argument. -/
structure FullCycle (θ : Θ) (β : Sensitivity) (V : Valuation Classes) : Prop where
  normalized : NormalizedCycle θ β V
  planar : PlanarCycle θ β V
  reduced : ∀ p, IsIntegralCurveOn p (fun _ => θ.field β) (Ici 0) →
    (∀ s, 0 < θ.freq (p 0) s) → (∃ t ≥ 0, p t ≠ p 0) → PlanarOrbit θ β p
  joint : ∀ w, IsJointTrajectoryOn θ.tree β w (Ici 0) →
    w 0 ∉ jointStableSet θ β V → JointImage θ β (realTimeLimits w)
  statistic : ∀ w, IsSufficientTrajectoryOn θ.tree β w (Ici 0) →
    (¬ Tendsto w atTop (𝓝 (θ.plane (shares β V)))) → SufficientOrbit θ β w
  chains : ∀ K, IsJointChainSet θ.tree β K →
    K ≠ {(V,propensity θ.tree β V)} →
    JointImage θ β K ∧ StatisticImage θ β (jointToSufficient '' K)

theorem full_cycle (hn : NormalizedCycle θ β V) (hp : PlanarCycle θ β V) :
    FullCycle θ β V := by
  refine ⟨hn,hp,fun _ => hp.nonstationary,?_,fun _ => hp.toSourceData.full_statistic,
    fun _ => hp.toSourceData.chain_images⟩
  intro w hw h
  obtain ⟨_,_,hc,_⟩ := hp.toSourceData.off_plane hw h
  exact hc.joint

theorem uniform_full_cycle :
    ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧
      ∃ b : Sensitivity, 0 < b ∧ ∀ θ ∈ U, ∀ β ≥ b,
        θ.w < θ.v ∧ θ.t < θ.z ∧ (∃! V, IsSVE θ.tree β V) ∧
        ∀ V, IsSVE θ.tree β V → SourceInstability θ β V ∧ FullCycle θ β V := by
  obtain ⟨U,ho,hp,b,hb,hall⟩ := uniform_planar_cycle
  refine ⟨U,ho,hp,b,hb,?_⟩
  intro θ hθ β hβ
  obtain ⟨hw,ht,hu,hs⟩ := hall θ hθ β hβ
  refine ⟨hw,ht,hu,?_⟩
  intro V hV
  obtain ⟨hi,hn,hc⟩ := hs V hV
  exact ⟨hi,full_cycle hn hc⟩

theorem centered_full_cycle (β : Sensitivity) (hb : (8 : ℝ) < β) :
    (∀ V, IsSVE baseTree β V ↔ V = 0) ∧ FullCycle centeredTable β 0 := by
  obtain ⟨hu,hn,hp⟩ := centered_planar_cycle β hb
  exact ⟨hu,full_cycle hn hp⟩

end CQL.Cycling.Robust
