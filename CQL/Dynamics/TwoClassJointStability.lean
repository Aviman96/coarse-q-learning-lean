module

public import CQL.Dynamics.TwoClassJointChart
import Mathlib.Tactic.Linarith

/-!
# Joint two-class Lyapunov stability

December 24, Corollary C.4, physical p. 75, lines 3849–3891.
Use the actual first frequency, which works even if the binary menu has
zero probability. Only the two chosen boundary levels need sign control.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.TwoClasses

variable {S : Type*} [Fintype S] [DecidableEq S] (h : TwoClasses S)
variable (T : ReducedTree S) (β : Sensitivity) {p : Valuation S}

include h in
private theorem residual_dist_le {z : ℝ → Valuation S × Valuation S}
    (hz : IsJointTrajectoryOn T β z (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    dist (binaryResidual T (z t)) 0 ≤ dist (binaryResidual T (z 0)) 0 := by
  have eq : binaryResidual T (z t) = Real.exp (-t) • binaryResidual T (z 0) :=
    funext fun i => h.residual_formula T β hz i ht
  rw [eq, dist_zero_right, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))

/-- The two strict contact inequalities persist for sufficiently small discrepancies.
The initial frequency can vary throughout the closed interval. -/
theorem history_trapping (unique : ∀ w, IsSVE T β w → w = p)
    {a b : ℝ} (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1)
    (lo : a < propensity T β p h.first) (hi : propensity T β p h.first < b) :
    ∃ δ > 0, ∀ z, IsJointTrajectoryOn T β z (Ici 0) →
      dist (binaryResidual T (z 0)) 0 < δ → (z 0).2 h.first ∈ Icc a b →
      ∀ t ≥ 0, (z t).2 h.first ∈ Icc a b := by
  have left := (h.history_sign T β ha unique lo.ne).1 lo
  have right := (h.history_sign T β hb unique hi.ne').2 hi
  have hl := (h.continuousAt_historyField T β ha).tendsto.eventually_const_lt left
  have hu := (h.continuousAt_historyField T β hb).tendsto.eventually_lt_const right
  obtain ⟨δ, hδ, inward⟩ := Metric.eventually_nhds_iff.mp (hl.and hu)
  refine ⟨δ, hδ, fun z hz he hx => ?_⟩
  let x (t : ℝ) := (z t).2 h.first
  let f (t : ℝ) := propensity T β (z t).1 h.first - x t
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt x (f t) (Ici 0) t :=
    (jointTrajectory_deriv_coords hz.2 ht h.first).2
  have contact (t : ℝ) (ht : 0 ≤ t) (r : ℝ) (e : x t = r) :
      f t = h.historyField T β (binaryResidual T (z t)) r := by
    have hv := h.valuation_eq T (hz.1 ht).2
    change (z t).1 = h.valuationAt T (binaryResidual T (z t)) (x t) at hv
    unfold f
    rw [hv, e]
    rfl
  have sign (t : ℝ) (ht : 0 ≤ t) := inward ((h.residual_dist_le T β hz ht).trans_lt he)
  exact fun t ht =>
    ⟨scalar_lower_of_contact hd hx.1 (fun s hs e =>
        (sign s hs).1.trans_eq (contact s hs a e).symm) t ht,
      scalar_upper_of_contact hd hx.2 (fun s hs e =>
        (contact s hs b e).trans_lt (sign s hs).2) t ht⟩

include h in
/-- Uniform closeness at every future time in both original components, for
arbitrary nearby admissible historical states, including nonzero discrepancies. -/
theorem joint_lyapunov (hp : IsSVE T β p) (unique : ∀ w, IsSVE T β w → w = p) :
    LyapunovStable (jointStateDomain S) (IsJointTrajectoryOn T β) (p, propensity T β p) := by
  intro ε hε
  let c := propensity T β p h.first
  have hc : c ∈ Ioo 0 1 := h.freq_mem_interval (propensity_mem_positiveSimplex T β p)
  have heq : h.historyAt T (0, c) = (p, propensity T β p) := by
    rw [show (0, c) = h.readHistory T (p, propensity T β p) from (h.read_equilibrium T β hp).symm]
    exact h.historyAt_read T ⟨trivial, propensity_mem_positiveSimplex T β p⟩
  obtain ⟨r, hr, back⟩ := Metric.continuousAt_iff.mp
    (h.continuousAt_historyAt T hc 0) ε hε
  let w := min r (min c (1-c)) / 2
  have hw : 0 < w := half_pos (lt_min hr (lt_min hc.1 (sub_pos.mpr hc.2)))
  have small : w < min r (min c (1-c)) := half_lt_self (lt_min hr (lt_min hc.1 (sub_pos.mpr hc.2)))
  obtain ⟨wr, wc, wd⟩ := (show w < r ∧ w < c ∧ w < 1-c by simpa only [lt_min_iff] using small)
  have ha : c-w ∈ Ioo 0 1 := ⟨sub_pos.mpr wc, (sub_lt_self _ hw).trans hc.2⟩
  have hb : c+w ∈ Ioo 0 1 := ⟨hc.1.trans (lt_add_of_pos_right _ hw), by linarith⟩
  obtain ⟨d, hd, trap⟩ := h.history_trapping T β unique ha hb (sub_lt_self _ hw)
    (lt_add_of_pos_right _ hw)
  obtain ⟨δ, hδ, read⟩ := Metric.continuousAt_iff.mp
    ((h.continuous_readHistory T).continuousAt (x := (p, propensity T β p)))
    (min d w) (lt_min hd hw)
  refine ⟨δ, hδ, fun q hq hdist => ?_⟩
  obtain ⟨z, hz0, hz, _⟩ := exists_unique_joint_forward T β q.1 ⟨q.2, hq.2⟩
  refine ⟨⟨z, hz0, hz⟩, fun y hy0 hy t ht => ?_⟩
  have init := read (show dist (y 0) (p, propensity T β p) < δ by rwa [hy0])
  rw [h.read_equilibrium T β hp, Prod.dist_eq, max_lt_iff] at init
  have hres : dist (binaryResidual T (y 0)) 0 < min d w := init.1
  have hfreq : |(y 0).2 h.first - c| < w := init.2.trans_le (min_le_right _ _)
  have start : (y 0).2 h.first ∈ Icc (c-w) (c+w) := by
    obtain ⟨l,u⟩ := abs_lt.mp hfreq
    exact ⟨by linarith, by linarith⟩
  obtain ⟨l,u⟩ := trap y hy (hres.trans_le (min_le_left _ _)) start t ht
  have near : dist (h.readHistory T (y t)) (0,c) < r := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨(h.residual_dist_le T β hy ht).trans_lt
      ((hres.trans_le (min_le_right _ _)).trans wr), ?_⟩
    change |(y t).2 h.first - c| < r
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have result := back near
  rwa [h.historyAt_read T (hy.1 ht), heq] at result

end CQL.TwoClasses
