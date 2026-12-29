module

public import CQL.Equilibrium.HighSingletonPattern
public import CQL.Dynamics.HighSingletonClusters
public import CQL.Math.CompactPathLimits
public import Mathlib.Topology.Separation.Connected

/-! Full selection in Appendix D.4, physical pp. 72–73, and Main Theorem 5.
The continuous finite-sensitivity branch has a connected compact limit set.
Each of finitely many possible positive-entry patterns supports at most one
joint cluster point, so the entire path converges. -/
@[expose] public section
noncomputable section

open Finset Filter Set
open scoped Topology
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem continuous_branch (h : Assumptions T) {z : ℝ} (hz : cutoff T h < z) :
    Continuous (branch T h hz) := by
  apply continuous_iff_continuousAt.mpr
  intro β
  apply tendsto_of_subseq_tendsto
  intro b hb
  have sve (i : ℕ) := (isSVE_iff_branch T h hz (b i) _).2 rfl
  have box (i : ℕ) := sveSet_subset_payoffBox (shift T z) (b i) (sve i)
  obtain ⟨v,_,φ,hφ,hu⟩ := (isCompact_payoffBox (shift T z)).tendsto_subseq box
  have hv := isSVE_of_tendsto (shift T z) (hb.comp hφ.tendsto_atTop) hu (fun n => sve (φ n))
  rw [(isSVE_iff_branch T h hz β v).1 hv] at hu
  exact ⟨φ,hu⟩

private def pattern (q : ChoiceProfile T.support) : Finset (Menu T.support × S) :=
  Finset.univ.filter fun p => 0 < q.val p.1 p.2

/-- D.4.p4–p6 / Main.Th5.p3–p5, including convergence in the entire
valuation and choice profile, and two positively selected maximizers on the same row. -/
theorem selected_limit (h : Assumptions T) {z : ℝ} (hz : cutoff T h < z) :
    ∃ (path : Sensitivity → Valuation S) (v : Valuation S) (q : ChoiceProfile T.support),
      (∀ β u, IsSVE (shift T z) β u ↔ u = path β) ∧ Tendsto path atTop (𝓝 v) ∧
      Tendsto (fun β => logitProfile T.support β (path β)) atTop (𝓝 q) ∧ IsVE (shift T z) v q ∧
      ∃ (ω : Menu T.support) (i j : S), 2 ≤ ω.val.card ∧ i ≠ j ∧ Maximizes T.support v ω i ∧
        Maximizes T.support v ω j ∧ 0 < q.val ω i ∧ 0 < q.val ω j := by
  let E := Valuation S × ChoiceProfile T.support
  let F : Sensitivity → E := fun β => (branch T h hz β,logitProfile T.support β (branch T h hz β))
  let Z : ℝ → E := F ∘ Real.toNNReal
  let K : Set E := payoffBox (shift T z) ×ˢ univ
  have finiteSVE (β : Sensitivity) := (isSVE_iff_branch T h hz β _).2 rfl
  have hK : IsCompact K := (isCompact_payoffBox (shift T z)).prod (isCompact_univ (X := ChoiceProfile T.support))
  have inK : ∀ᶠ t in atTop, Z t ∈ K :=
    .of_forall fun t => ⟨sveSet_subset_payoffBox _ _ (finiteSVE t.toNNReal),trivial⟩
  have cb := continuous_branch T h hz
  have cF : Continuous F := cb.prodMk ((continuous_logitProfile_joint T.support).comp (cb.prodMk continuous_id))
  have connected := isConnected_realTimeLimits hK inK (cF.comp continuous_real_toNNReal).continuousOn
  have cluster (p : E) (hp : p ∈ realTimeLimits Z) : JointCluster T (z := z) p.1 p.2 := by
    obtain ⟨t,ht,hl⟩ := hp
    exact ⟨fun n => (t n).toNNReal,fun n => branch T h hz (t n).toNNReal,Real.tendsto_toNNReal_atTop.comp ht,
      fun n => finiteSVE _, (continuous_fst.tendsto p).comp hl,(continuous_snd.tendsto p).comp hl⟩
  have inj : Set.InjOn (fun p : E => pattern T p.2) (realTimeLimits Z) := by
    intro x hx y hy he
    have same (ω : Menu T.support) (s : S) : 0 < x.2.val ω s ↔ 0 < y.2.val ω s := by
      have hh := Finset.ext_iff.mp he (ω,s)
      simpa only [pattern,Finset.mem_filter,Finset.mem_univ,true_and] using hh
    obtain ⟨hv,hq⟩ := cluster_eq_of_pattern T h hz (cluster x hx) (cluster y hy) same
    exact Prod.ext hv hq
  have finite : (realTimeLimits Z).Finite := Set.Finite.of_finite_image (Set.toFinite _) inj
  have only : (realTimeLimits Z).Subsingleton :=
    (realTimeLimits Z).subsingleton_or_nontrivial.resolve_right fun hn => (connected.2.infinite_of_nontrivial hn) finite
  obtain ⟨p,hp⟩ := connected.1
  have hl : Tendsto Z atTop (𝓝 p) := hK.tendsto_nhds_of_unique_mapClusterPt inK
    (fun x _ hx => only (mem_realTimeLimits_iff_mapClusterPt.mpr hx) hp)
  have fLimit : Tendsto F atTop (𝓝 p) := by
    have he := hl.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    simpa [Z,Function.comp_def] using he
  obtain ⟨b,u,hb,hs,hu,hq⟩ := cluster p hp
  obtain ⟨hv,hm⟩ := cluster_mixes T h hz hb hs hu hq
  exact ⟨branch T h hz,p.1,p.2,isSVE_iff_branch T h hz,(continuous_fst.tendsto p).comp fLimit,
    (continuous_snd.tendsto p).comp fLimit,hv,cluster_tied_maximizers T hv hm⟩

end CQL.HighSingleton
