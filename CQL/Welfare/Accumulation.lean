module

public import CQL.Probability.JointLimitSet
public import CQL.Welfare.Accounting
public import Mathlib.Topology.Order.LiminfLimsup

import Mathlib.Tactic.Linarith

/-!
# Subsequential limits of realized welfare

24 December 2026, Main Proposition 5(i), lines 1142–1160, and Appendix
F.2(i), lines 6170–6185 and 6200–6214 (physical PDF pp. 29, 107–108).
The physical sequence stays in a compact set. This permits extraction
along any scalar subsequence and rules out unbounded excursions in the
convergence criterion. All endpoints are attained on the joint limit set.
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace CQL
open CQL (realizedWelfare)

section Projection

variable {E : Type*} [MetricSpace E] {z : ℕ → E} {u : ℕ → ℝ} {g : E → ℝ} {K : Set E}

/-- Discrete subsequences use strictly increasing observation indices. -/
theorem mem_subsequentialLimits_iff_mapClusterPt {p : E} :
    p ∈ subsequentialLimits z ↔ MapClusterPt p atTop z := by
  constructor
  · rintro ⟨j, hj, hp⟩
    exact hp.mapClusterPt.of_comp hj.tendsto_atTop
  · intro hp
    exact hp.tendsto_subseq

/-- A vanishing scalar error preserves exactly the continuous image of
the joint accumulation set when the path stays in a compact set. -/
theorem subsequentialLimits_eq_image_of_tendsto_sub (hK : IsCompact K)
    (hz : ∀ n, z n ∈ K) (hg : Continuous g)
    (hd : Tendsto (fun n => u n - g (z n)) atTop (𝓝 0)) :
    subsequentialLimits u = g '' subsequentialLimits z := by
  have transfer {j : ℕ → ℕ} (hj : StrictMono j) {p : E}
      (hp : Tendsto (fun n => z (j n)) atTop (𝓝 p)) :
      Tendsto (fun n => u (j n)) atTop (𝓝 (g p)) := by
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      (hd.comp hj.tendsto_atTop).add ((hg.tendsto p).comp hp)
  apply Set.Subset.antisymm
  · rintro w ⟨j, hj, hw⟩
    obtain ⟨p, _, i, hi, hp⟩ := hK.tendsto_subseq (x := fun n => z (j n)) (fun n => hz (j n))
    exact ⟨p, ⟨j ∘ i, hj.comp hi, hp⟩,
      tendsto_nhds_unique (transfer (hj.comp hi) hp) (hw.comp hi.tendsto_atTop)⟩
  · rintro _ ⟨p, ⟨j, hj, hp⟩, rfl⟩
    exact ⟨j, hj, transfer hj hp⟩

private theorem scalar_bounds_of_tendsto_sub (hK : IsCompact K) (hz : ∀ n, z n ∈ K)
    (hg : Continuous g) (hd : Tendsto (fun n => u n - g (z n)) atTop (𝓝 0)) :
    atTop.IsBoundedUnder (· ≥ ·) u ∧ atTop.IsBoundedUnder (· ≤ ·) u := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have hb (n : ℕ) : -B ≤ g (z n) ∧ g (z n) ≤ B := abs_le.mp (hB _ (hz n))
  constructor
  · apply isBoundedUnder_of_eventually_ge (a := -B - 1)
    filter_upwards [hd.eventually_const_lt (neg_lt_zero.mpr one_pos)] with n hn
    linarith [(hb n).1]
  · apply isBoundedUnder_of_eventually_le (a := B + 1)
    filter_upwards [hd.eventually_lt_const one_pos] with n hn
    linarith [(hb n).2]

end Projection

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Joint limit-set properties and their scalar welfare consequences for a
single path. The limit set and both endpoints may depend on the path. -/
structure WelfareAccumulation (T : ReducedTree S) (β : Sensitivity)
    (z : ℕ → Valuation S × Valuation S) (u : ℕ → ℝ) : Prop where
  nonempty : (subsequentialLimits z).Nonempty
  compact : IsCompact (subsequentialLimits z)
  connected : IsConnected (subsequentialLimits z)
  subset_domain : subsequentialLimits z ⊆ jointStateDomain S
  invariant : ∀ t ≥ 0, jointFlow T β t '' subsequentialLimits z = subsequentialLimits z
  difference : Tendsto (fun n => u n - welfareStatistic (z n)) atTop (𝓝 0)
  projection : subsequentialLimits u = welfareStatistic '' subsequentialLimits z
  interval : welfareStatistic '' subsequentialLimits z = Icc (liminf u atTop) (limsup u atTop)
  minimum : IsLeast (welfareStatistic '' subsequentialLimits z) (liminf u atTop)
  maximum : IsGreatest (welfareStatistic '' subsequentialLimits z) (limsup u atTop)
  convergence : ∀ c, Tendsto u atTop (𝓝 c) ↔ ∀ p ∈ subsequentialLimits z, welfareStatistic p = c

namespace WelfareAccumulation

variable {T : ReducedTree S} {β : Sensitivity} {z : ℕ → Valuation S × Valuation S} {u : ℕ → ℝ}

/-- Projection, both attained endpoints, and convergence for the same path. -/
theorem of_compact_path {K : Set (Valuation S × Valuation S)} (hK : IsCompact K)
    (hz : ∀ n, z n ∈ K) (hc : IsCompact (subsequentialLimits z))
    (hconn : IsConnected (subsequentialLimits z)) (hD : subsequentialLimits z ⊆ jointStateDomain S)
    (hI : ∀ t ≥ 0, jointFlow T β t '' subsequentialLimits z = subsequentialLimits z)
    (hd : Tendsto (fun n => u n - welfareStatistic (z n)) atTop (𝓝 0)) :
    WelfareAccumulation T β z u := by
  have proj := subsequentialLimits_eq_image_of_tendsto_sub hK hz continuous_welfareStatistic hd
  obtain ⟨hlo, hhi⟩ := scalar_bounds_of_tendsto_sub hK hz continuous_welfareStatistic hd
  have image : welfareStatistic '' subsequentialLimits z = {w | MapClusterPt w atTop u} :=
    proj.symm.trans (Set.ext fun _ => mem_subsequentialLimits_iff_mapClusterPt)
  have hmin : IsLeast (welfareStatistic '' subsequentialLimits z) (liminf u atTop) := by
    rw [image]
    exact isLeast_mapClusterPt_liminf hhi.isCoboundedUnder_ge hlo
  have hmax : IsGreatest (welfareStatistic '' subsequentialLimits z) (limsup u atTop) := by
    rw [image]
    exact isGreatest_mapClusterPt_limsup hlo.isCoboundedUnder_le hhi
  refine ⟨hconn.nonempty, hc, hconn, hD, hI, hd, proj, ?_, hmin, hmax, ?_⟩
  · have h := hconn.image welfareStatistic continuous_welfareStatistic.continuousOn
    exact Set.Subset.antisymm (fun _ hw => ⟨hmin.2 hw, hmax.2 hw⟩)
      (h.isPreconnected.ordConnected.out hmin.1 hmax.1)
  · intro c
    constructor
    · intro hu p hp
      have hw : welfareStatistic p ∈ subsequentialLimits u :=
        proj.symm ▸ mem_image_of_mem welfareStatistic hp
      obtain ⟨j, hj, hlim⟩ := hw
      exact tendsto_nhds_unique hlim (hu.comp hj.tendsto_atTop)
    · intro h
      obtain ⟨p, hp, ep⟩ := hmin.1
      obtain ⟨q, hq, eq⟩ := hmax.1
      exact tendsto_of_liminf_eq_limsup (ep.symm.trans (h p hp)) (eq.symm.trans (h q hq)) hhi hlo

/-- The singleton formulation in F.2(i), with the constant identified. -/
theorem singleton_iff (h : WelfareAccumulation T β z u) (c : ℝ) :
    subsequentialLimits u = {c} ↔ ∀ p ∈ subsequentialLimits z, welfareStatistic p = c := by
  rw [h.projection]
  constructor
  · intro he p hp
    exact Set.mem_singleton_iff.mp (he ▸ mem_image_of_mem welfareStatistic hp)
  · intro he
    obtain ⟨p, hp⟩ := h.nonempty
    apply Set.Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      exact Set.mem_singleton_iff.mpr (he q hq)
    · exact Set.singleton_subset_iff.mpr ⟨p, hp, he p hp⟩

/-- The existence of a scalar limit is equivalent to constancy on the
joint limit set. This does not require the joint path itself to converge. -/
theorem converges_iff (h : WelfareAccumulation T β z u) :
    (∃ c, Tendsto u atTop (𝓝 c)) ↔ ∃ c, ∀ p ∈ subsequentialLimits z, welfareStatistic p = c :=
  exists_congr h.convergence

end WelfareAccumulation

namespace Probability

variable {A Ω : Type*} [Fintype A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
  [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

/-- One probability-one event for every horizon, limit and endpoint at fixed
parameters. Only the retained labels contribute prior mass or prior rewards. -/
theorem ObjectiveSampling.welfareAccounting_and_accumulation (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P,
      let r := fun k => reward X k x
      let z := jointObservationState D X κ v₀ x
      (∀ n : ℕ, ((n : ℝ) + priorMass (retainedPrior D κ)) * welfareStatistic (z n) =
        (∑ s : D.ActiveClass, κ.val s.val * v₀ s.val) + ∑ k ∈ Finset.range n, r k) ∧
      WelfareAccumulation D.reducedTree β z (realizedWelfare r) := by
  filter_upwards [h.welfareAccounting hm, h.compact_joint_path hm, h.jointLimitSet hm] with x ha hk hl
  obtain ⟨K, hK, _, _, hz⟩ := hk
  obtain ⟨_, hc, hconn, hD, hI, _⟩ := hl
  exact ⟨ha.1, WelfareAccumulation.of_compact_path hK hz hc hconn hD hI ha.2⟩

/-- Almost-sure welfare accumulation for the physical joint sequence. -/
theorem ObjectiveSampling.welfareAccumulation (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, WelfareAccumulation D.reducedTree β (jointObservationState D X κ v₀ x)
      (realizedWelfare (fun k => reward X k x)) := by
  filter_upwards [h.welfareAccounting_and_accumulation hm] with x hx
  exact hx.2

end Probability
end CQL
