module

public import CQL.Dynamics.JointSemiflow
public import CQL.Dynamics.Stability
import Mathlib.Topology.Compactness.Compact

/-!
# Compact subsets of the local basin

December 24, A.10, lines 2517–2527, physical p. 58. Initial states and
neighborhoods are relative to the strictly positive simplex. The compact
set lies inside the basin and need not be forward invariant.
-/

@[expose] public section
noncomputable section

open Set Metric Filter
open scoped Topology

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {β : Sensitivity}
local notation "E" => Valuation S × Valuation S
variable {p : Valuation S × Valuation S}

/-- Lyapunov stability upgrades pointwise convergence to uniform attraction
on any compact set of admissible starts for which convergence is known. -/
theorem LyapunovStable.jointFlow_attracts_compact
    (hs : LyapunovStable (jointStateDomain S) (IsJointTrajectoryOn T β) p)
    {K : Set E} (hK : IsCompact K) (hD : K ⊆ jointStateDomain S)
    (hconv : ∀ q ∈ K, Tendsto (fun u => jointFlow T β u q) atTop (𝓝 p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b > (0 : ℝ), ∀ q ∈ K, ∀ t ≥ b, dist (jointFlow T β t q) p < ε := by
  obtain ⟨δ,hδ,hstable⟩ := hs ε hε
  let Good (A : Set E) :=
    ∃ b > (0 : ℝ), ∀ q ∈ A, ∀ t ≥ b, dist (jointFlow T β t q) p < ε
  apply hK.induction_on (p := Good)
  · exact ⟨1,one_pos,fun _ hx => False.elim hx⟩
  · rintro A B hab ⟨b,hb,h⟩
    exact ⟨b,hb,fun q hq => h q (hab hq)⟩
  · rintro A B ⟨a,ha,h⟩ ⟨b,hb,h'⟩
    refine ⟨max a b,ha.trans_le (le_max_left _ _),?_⟩
    rintro q (hq|hq) t ht
    · exact h q hq t ((le_max_left _ _).trans ht)
    · exact h' q hq t ((le_max_right _ _).trans ht)
  · intro x hx
    obtain ⟨b,hb,henter⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (Metric.tendsto_nhds.mp (hconv x hx) δ hδ)).exists
    have hc : ContinuousOn (fun y => jointFlow T β b y) K :=
      (jointFlow_continuousOn T β).comp (continuousOn_const.prodMk continuousOn_id)
        (fun y hy => ⟨hb.le,hD hy⟩)
    let U := K ∩ (fun y => jointFlow T β b y) ⁻¹' ball p δ
    have hU : U ∈ 𝓝[K] x := inter_mem self_mem_nhdsWithin
      ((hc x hx).preimage_mem_nhdsWithin (isOpen_ball.mem_nhds henter))
    refine ⟨U,hU,b,hb,?_⟩
    intro q hq t ht
    have hdq := hD hq.1
    have hdb := jointFlow_mem T β hdq hb.le
    have h := (hstable _ hdb hq.2).2 _ (jointFlow_zero T β hdb) (jointFlow_trajectory T β hdb)
      (t-b) (sub_nonneg.mpr ht)
    rwa [← jointFlow_add T β hdq (sub_nonneg.mpr ht) hb.le, sub_add_cancel] at h

/-- A compact relative neighborhood over which the attraction time for
each requested accuracy is uniform. The positive-frequency condition
uses an ambient open set and the unit-mass equation uses a closed one. -/
theorem LocallyAsymptoticallyStable.jointFlow_compact_basin
    (hs : LocallyAsymptoticallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) p)
    (hp : p ∈ jointStateDomain S) :
    ∃ r > (0 : ℝ), ∃ K : Set E, IsCompact K ∧ K ⊆ jointStateDomain S ∧
      (∀ q ∈ jointStateDomain S, dist q p < r → q ∈ K) ∧
      ∀ ε > (0 : ℝ), ∃ b > (0 : ℝ), ∀ q ∈ K, ∀ t ≥ b, dist (jointFlow T β t q) p < ε := by
  obtain ⟨ρ,hρ,hlocal⟩ := hs.2
  have hpos : univ ×ˢ positiveFrequencyDomain S ∈ 𝓝 p :=
    (isOpen_univ.prod (isOpen_positiveFrequencyDomain S)).mem_nhds
      ⟨mem_univ _,mem_positiveFrequencyDomain.mpr hp.2.1⟩
  obtain ⟨r,hr,hball⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hpos (ball_mem_nhds p hρ))
  let A : Set E := {q | ∑ s, q.2 s = 1}
  have hA : IsClosed A :=
    isClosed_eq (continuous_finsetSum _ (fun s _ => (continuous_apply s).comp continuous_snd))
      continuous_const
  let K := closedBall p r ∩ A
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right hA
  have hD : K ⊆ jointStateDomain S := by
    intro q hq
    exact ⟨mem_univ _,mem_positiveFrequencyDomain.mp (hball hq.1).1.2,hq.2⟩
  have hconv (q : E) (hq : q ∈ K) : Tendsto (fun u => jointFlow T β u q) atTop (𝓝 p) :=
    (hlocal q (hD hq) (hball hq.1).2).2 _
      (jointFlow_zero T β (hD hq)) (jointFlow_trajectory T β (hD hq))
  exact ⟨r,hr,K,hK,hD,fun _ hq hd => ⟨mem_closedBall.mpr hd.le,hq.2.2⟩,
    fun _ hε => hs.1.jointFlow_attracts_compact hK hD hconv hε⟩

end CQL
