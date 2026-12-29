module

public import CQL.ExponentialLearning.Family
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith

/-!
# Compact intervals exhausting the natural domain

Sublevels of the potential are closed even at a finite endpoint. Fatou's lemma
would put a missing finite limit point back into the natural domain. Integrability
of the conjugate density bounds the length of every sublevel.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal Topology

namespace CQL.ExponentialLearning.Family

variable {Ω : Type*} [MeasurableSpace Ω] (F : Family Ω)

/-- On this set the conjugate density is at least `exp (-w * r)` for positive `w`. -/
def level (z r : ℝ) : Set ℝ := {θ | θ ∈ F.domain ∧ F.potential z θ ≤ r}

theorem mem_level_iff (z r θ : ℝ) :
    θ ∈ F.level z r ↔
      (∫⁻ x, ENNReal.ofReal (exp (θ * F.stat x)) ∂F.carrier) ≤
        ENNReal.ofReal (exp (r + θ * z)) := by
  have hn : 0 ≤ᵐ[F.carrier] fun x ↦ exp (θ * F.stat x) :=
    ae_of_all _ fun _ ↦ (exp_pos _).le
  have he (ht : θ ∈ F.domain) :
      ((∫⁻ x, ENNReal.ofReal (exp (θ * F.stat x)) ∂F.carrier) ≤
        ENNReal.ofReal (exp (r + θ * z))) ↔ F.potential z θ ≤ r := by
    have hi : Integrable (fun x ↦ exp (θ * F.stat x)) F.carrier := ht
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
      ENNReal.ofReal_le_ofReal_iff (exp_pos _).le, potential, sub_le_iff_le_add]
    exact (log_le_iff_le_exp (mgf_pos' F.nonzero hi)).symm
  constructor
  · exact fun h ↦ (he h.1).mpr h.2
  · intro h
    have hm : Measurable (fun x ↦ exp (θ * F.stat x)) :=
      (measurable_const.mul F.measurable).exp
    have ht : θ ∈ F.domain :=
      (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn).mp
        (lt_of_le_of_lt h ENNReal.ofReal_lt_top).ne
    exact ⟨ht, (he ht).mp h⟩

theorem closed_level (z r : ℝ) : IsClosed (F.level z r) := by
  apply isSeqClosed_iff_isClosed.mp
  intro u θ hu hlim
  let f (t : ℝ) (x : Ω) := ENNReal.ofReal (exp (t * F.stat x))
  have hm (n : ℕ) : Measurable (f (u n)) :=
    (measurable_const.mul F.measurable).exp.ennreal_ofReal
  have he (x : Ω) : f θ x = liminf (fun n ↦ f (u n) x) atTop :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hlim.mul_const (F.stat x)).rexp)).liminf_eq.symm
  apply (F.mem_level_iff z r θ).mpr
  change (∫⁻ x, f θ x ∂F.carrier) ≤ _
  simp_rw [he]
  refine (lintegral_liminf_le hm).trans ?_
  have hb : Tendsto (fun n ↦ ENNReal.ofReal (exp (r + u n * z))) atTop
      (𝓝 (ENNReal.ofReal (exp (r + θ * z)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hlim.mul_const z).const_add r).rexp
  exact (liminf_le_liminf (Eventually.of_forall fun n ↦ (F.mem_level_iff z r _).mp (hu n))).trans_eq
    hb.liminf_eq

theorem level_interval {z r x y : ℝ} (hx : x ∈ F.level z r) (hy : y ∈ F.level z r) :
    Icc x y ⊆ F.level z r :=
  ((F.convex_potential z).convex_le r).ordConnected.out hx hy

theorem compact_level {w z : ℝ} (hw : 0 < w) (hp : F.Proper w z) (r : ℝ) :
    IsCompact (F.level z r) := by
  let q := exp (-w * r)
  have hq : 0 < q := exp_pos _
  let M := ∫ t, F.weight w z t ∂F.base
  have bound {x y : ℝ} (hx : x ∈ F.level z r) (hy : y ∈ F.level z r) : y - x ≤ M / q := by
    have hsub : Icc x y ⊆ F.domain := fun _ ht ↦ (F.level_interval hx hy ht).1
    have hres : F.base.restrict (Icc x y) = volume.restrict (Icc x y) :=
      Measure.restrict_restrict_of_subset hsub
    have hqint : IntegrableOn (fun _ ↦ q) (Icc x y) F.base := by
      rw [IntegrableOn, hres]
      exact integrableOn_const (by rw [volume_Icc]; exact ENNReal.ofReal_ne_top)
    have hfi : Integrable (F.weight w z) F.base := hp
    have hcmp : (∫ _t in Icc x y, q ∂F.base) ≤ ∫ t in Icc x y, F.weight w z t ∂F.base := by
      refine setIntegral_mono_on hqint hfi.integrableOn measurableSet_Icc ?_
      intro t ht
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (F.level_interval hx hy ht).2
        (neg_nonpos.mpr hw.le))
    have hu := hcmp.trans (setIntegral_le_integral hfi
      (ae_of_all _ fun t ↦ (F.weight_pos w z t).le))
    rw [hres, setIntegral_const, volume_real_Icc, smul_eq_mul] at hu
    exact (le_div_iff₀ hq).mpr ((mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le).trans hu)
  apply Metric.isCompact_of_isClosed_isBounded (F.closed_level z r)
  refine Metric.isBounded_iff.mpr ⟨M / q, fun x hx y hy ↦ ?_⟩
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [bound hx hy], bound hy hx⟩

/-- A mode exists on D and its mean parameter is `z`. -/
theorem exists_mode {w z : ℝ} (hw : 0 < w) (hp : F.Proper w z) :
    ∃ c ∈ F.domain, F.mean c = z := by
  obtain ⟨x, hx⟩ := F.inhabited
  obtain ⟨c, hc, hmin⟩ := (F.compact_level hw hp (F.potential z x)).exists_isMinOn
    ⟨x, hx, le_rfl⟩ (f := F.potential z)
      (fun _ ht ↦ (F.hasDerivAt_potential z ht.1).continuousAt.continuousWithinAt)
  have hl : IsLocalMin (F.potential z) c := by
    filter_upwards [F.regular.eventually_mem hc.1] with t ht
    by_cases h : F.potential z t ≤ F.potential z x
    · exact hmin (show t ∈ F.level z (F.potential z x) from ⟨ht, h⟩)
    · exact hc.2.trans (le_of_not_ge h)
  exact ⟨c, hc.1, sub_eq_zero.mp (hl.hasDerivAt_eq_zero (F.hasDerivAt_potential z hc.1))⟩

/-- Both endpoints have the same potential, including for a singleton interval. -/
theorem level_endpoints {w z : ℝ} (hw : 0 < w) (hp : F.Proper w z) {r c : ℝ}
    (hc : c ∈ F.level z r) :
    ∃ a b, F.level z r = Icc a b ∧ a ≤ c ∧ c ≤ b ∧
      F.potential z a = r ∧ F.potential z b = r := by
  have hK := F.compact_level hw hp r
  let a := sInf (F.level z r)
  let b := sSup (F.level z r)
  have ha : a ∈ F.level z r := hK.sInf_mem ⟨c, hc⟩
  have hb : b ∈ F.level z r := hK.sSup_mem ⟨c, hc⟩
  have he : F.level z r = Icc a b := Subset.antisymm
    (fun _ ht ↦ ⟨csInf_le hK.bddBelow ht, le_csSup hK.bddAbove ht⟩) (F.level_interval ha hb)
  have near {x : ℝ} (hx : x ∈ F.domain) (h : F.potential z x < r) :
      ∀ᶠ t in 𝓝 x, t ∈ Icc a b := by
    rw [← he]
    filter_upwards [F.regular.eventually_mem hx,
      (F.hasDerivAt_potential z hx).continuousAt.eventually (gt_mem_nhds h)] with t ht hlt
    exact ⟨ht, le_of_lt hlt⟩
  refine ⟨a, b, he, (he ▸ hc : c ∈ Icc a b).1, (he ▸ hc : c ∈ Icc a b).2,
    ha.2.eq_or_lt.resolve_right ?_, hb.2.eq_or_lt.resolve_right ?_⟩
  · intro h
    obtain ⟨t, ht, hlt⟩ := ((near ha.1 h).filter_mono (nhdsWithin_le_nhds
      (s := Iio a)) |>.and self_mem_nhdsWithin).exists
    exact (not_lt.mpr ht.1) hlt
  · intro h
    obtain ⟨t, ht, hgt⟩ := ((near hb.1 h).filter_mono (nhdsWithin_le_nhds
      (s := Ioi b)) |>.and self_mem_nhdsWithin).exists
    exact (not_lt.mpr ht.2) hgt

end CQL.ExponentialLearning.Family
