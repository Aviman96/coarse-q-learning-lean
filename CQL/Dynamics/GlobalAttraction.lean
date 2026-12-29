module

public import CQL.Dynamics.JointSemiflow
public import CQL.Dynamics.ConstantTargetStability
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith

/-! ## Compact uniform attraction under global asymptotic stability

Appendix A, Corollary A.6, lines 385–403 (physical p. 51). Lyapunov stability
converts pointwise attraction into uniform attraction from each compact set.
Full forward image equality then forces any nonempty compact invariant set
to consist of the globally attracting point alone.
-/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {β : Sensitivity}
  {p : Valuation S × Valuation S}

/-- A single threshold works for every initial state in the given compact set
and every later time. -/
theorem GloballyAsymptoticallyStable.jointFlow_uniform_attraction
    (hg : GloballyAsymptoticallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) p)
    {K : Set (Valuation S × Valuation S)} (hK : IsCompact K) (hD : K ⊆ jointStateDomain S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b ≥ (0:ℝ), ∀ q ∈ K, ∀ t ≥ b, dist (jointFlow T β t q) p < ε := by
  obtain ⟨δ,hδ,hstable⟩ := hg.1 ε hε
  let Good (A : Set (Valuation S × Valuation S)) :=
    ∃ b ≥ (0:ℝ), ∀ q ∈ A, ∀ t ≥ b, dist (jointFlow T β t q) p < ε
  apply hK.induction_on (p := Good)
  · exact ⟨0,le_rfl,fun _ hx => False.elim hx⟩
  · rintro A B hab ⟨b,hb,h⟩
    exact ⟨b,hb,fun q hq => h q (hab hq)⟩
  · rintro A B ⟨a,ha,h⟩ ⟨b,hb,h'⟩
    refine ⟨max a b,ha.trans (le_max_left _ _),?_⟩
    rintro q (hq|hq) t ht
    · exact h q hq t ((le_max_left _ _).trans ht)
    · exact h' q hq t ((le_max_right _ _).trans ht)
  · intro x hx
    have hd := hD hx
    have hconv := (hg.2 x hd).2 _ (jointFlow_zero T β hd) (jointFlow_trajectory T β hd)
    obtain ⟨b,hb,henter⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (Metric.tendsto_nhds.mp hconv δ hδ)).exists
    have htime (y : Valuation S × Valuation S) (_ : y ∈ K) :
        (b,y) ∈ Ici (0:ℝ) ×ˢ jointStateDomain S := ⟨hb,hD ‹_›⟩
    have hc : ContinuousOn (fun y => jointFlow T β b y) K :=
      (jointFlow_continuousOn T β).comp (continuousOn_const.prodMk continuousOn_id) htime
    let U := K ∩ (fun y => jointFlow T β b y) ⁻¹' ball p δ
    have hU : U ∈ 𝓝[K] x := inter_mem self_mem_nhdsWithin
      ((hc x hx).preimage_mem_nhdsWithin (isOpen_ball.mem_nhds henter))
    refine ⟨U,hU,b,hb,?_⟩
    intro q hq t ht
    have hdq := hD hq.1
    have hdqb := jointFlow_mem T β hdq hb
    have hs := (hstable _ hdqb hq.2).2 _ (jointFlow_zero T β hdqb) (jointFlow_trajectory T β hdqb)
      (t-b) (sub_nonneg.mpr ht)
    rwa [← jointFlow_add T β hdq (sub_nonneg.mpr ht) hb, sub_add_cancel] at hs

/-- A nonempty compact set carried onto itself at every forward time reduces to
the GAS point. Forward inclusion alone does not supply the preimages used here. -/
theorem GloballyAsymptoticallyStable.compact_invariant_eq_singleton
    (hg : GloballyAsymptoticallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) p)
    {L : Set (Valuation S × Valuation S)} (hL : IsCompact L) (hD : L ⊆ jointStateDomain S)
    (hn : L.Nonempty) (hinv : ∀ t ≥ (0:ℝ), jointFlow T β t '' L = L) : L = {p} := by
  have uniq (y : Valuation S × Valuation S) (hy : y ∈ L) : y=p := by
    by_contra hne
    obtain ⟨b,hb,h⟩ := hg.jointFlow_uniform_attraction hL hD (dist_pos.mpr hne)
    obtain ⟨x,hx,hxy⟩ := (hinv b hb) ▸ hy
    exact (lt_irrefl (dist y p)) (hxy ▸ h x hx b le_rfl)
  apply Set.Subset.antisymm
  · exact fun y hy => Set.mem_singleton_iff.mpr (uniq y hy)
  · obtain ⟨y,hy⟩ := hn
    exact Set.singleton_subset_iff.mpr (uniq y hy ▸ hy)

end CQL
