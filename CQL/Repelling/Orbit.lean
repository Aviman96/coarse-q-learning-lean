module

public import CQL.Repelling.Window

/-! # The whole periodic orbit lies in a shrinking neighborhood -/

@[expose] public section
noncomputable section
namespace CQL.Repelling
open Examples.BalancedExample PlanarReturn Real AnalyticFlow Set Filter
open scoped Topology

theorem trace_small {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p in 𝓝 base, ∀ t ∈ Icc 0 (period+1), ‖trace p t‖ < δ := by
  let A (q : Plane × ℝ) := (start q.1,q.2)
  let O := {q : Plane × ℝ | A q ∈ domain univ field ∧ ‖trace q.1 q.2‖ < δ}
  have ho : IsOpen O := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro q hq
    have ha : ContinuousAt A q :=
      ((analytic_start q.1).continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
    have hf := (analyticOnNhd_flow isOpen_univ analytic (A q) hq.1).continuousAt.comp ha
    have hh : ContinuousAt (fun q : Plane × ℝ => trace q.1 q.2) q := by
      change ContinuousAt (fun q : Plane × ℝ => fromScaled q.1.1 ((flow univ field ∘ A) q).2.1) q
      unfold fromScaled back
      fun_prop
    exact (ha.eventually ((isOpen_domain isOpen_univ analytic).eventually_mem hq.1)).and
      (hh.norm.eventually (gt_mem_nhds hq.2))
  have hs : {base} ×ˢ Icc 0 (period+1) ⊆ O := by
    rintro ⟨p,t⟩ ⟨rfl : p = base,_⟩
    refine ⟨(circle_reaches r₀ t).mem_domain,?_⟩
    change ‖fromScaled 0 (arc base t)‖ < δ
    have he (z : Plane) : fromScaled 0 z = 0 := by simp [fromScaled]
    rwa [he,norm_zero]
  obtain ⟨U,V,hu,_,hb,hv,he⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc ho hs
  filter_upwards [hu.eventually_mem (hb (mem_singleton base))] with p hp
  exact fun t ht => (he (show (p,t) ∈ U ×ˢ V from ⟨hp,hv ht⟩)).2

def solutionAt (ε x t : ℝ) := flow univ (gap ε) (line x,t)

structure Orbit (ε x t : ℝ) : Prop where
  positive : 0 < t
  initial : solutionAt ε x 0 = line x
  equation : ∀ u, HasDerivAt (solutionAt ε x) (gap ε (solutionAt ε x u)) u
  periodic : Function.Periodic (solutionAt ε x) t
  nonconstant : ∃ u, solutionAt ε x u ≠ solutionAt ε x 0
  repelling : ∃ P T, Repels ε x t P T

theorem orbit_of_repels {ε x t : ℝ} {P T : ℝ → ℝ} (h : Repels ε x t P T) :
    Orbit ε x t := by
  have hr := h.hits.self_of_nhds.2
  rw [h.duration,h.fixed] at hr
  have hm (u : ℝ) : (line x,u) ∈ domain univ (gap ε) :=
    PeriodRegion.all_times (analytic_gap ε) (show line x ∈ PeriodRegion.returning univ (gap ε)
      from ⟨t,h.positive,hr⟩) u
  have hz : solutionAt ε x 0 = line x := flow_zero (analytic_gap ε) (mem_univ _)
  have he (u) : HasDerivAt (solutionAt ε x) (gap ε (solutionAt ε x u)) u :=
    hasDerivAt_flow isOpen_univ (analytic_gap ε) (hm u)
  have hall : PeriodRegion.Entire univ (gap ε) (solutionAt ε x) :=
    ⟨subset_univ _,fun u _ => (he u).hasDerivWithinAt⟩
  refine ⟨h.positive,hz,he,hall.periodic_of_return (analytic_gap ε) (by rwa [hz]),?_,P,T,h⟩
  by_contra! hconst
  have hc : solutionAt ε x = fun _ => line x := funext fun u => (hconst u).trans hz
  have he0 := he 0
  rw [hz,hc] at he0
  have hzero := he0.unique (hasDerivAt_const (0:ℝ) (line x))
  have hx := h.crossing
  rw [hzero,normal_height,map_zero] at hx
  exact lt_irrefl _ hx

namespace Family
variable {τ : Plane → ℝ} {r : ℝ → ℝ} (h : Family τ r)
include h

theorem repels : ∀ᶠ s in 𝓝[>] (0:ℝ),
    Repels (s^2) (s*r s) (τ (s,r s)) (mapAt τ s) (timeAt τ s) := by
  have hh := h.toSection
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (h.param_limit.eventually gap_crossing),
    nhdsWithin_le_nhds (h.param_limit.eventually hh.multiplier),
    nhdsWithin_le_nhds (h.param_limit.eventually hh.local_hit),
    nhdsWithin_le_nhds h.fixed,nhdsWithin_le_nhds h.closed] with s hs hc hm hl he hp
  have hs' : 0 < s := hs
  obtain ⟨ht,ha,hd,hz⟩ := hl hs'
  have ef : mapAt τ s (s*r s) = s*r s := by rw [mapAt,mul_div_cancel_left₀ _ hs'.ne',he]
  have et : timeAt τ s (s*r s) = τ (s,r s) := by rw [timeAt,mul_div_cancel_left₀ _ hs'.ne']
  have hx := hc hs'
  have hg := hm hs' he
  exact ⟨hp.1,hx,ef,et,ht,ha,hz,uniqueness hx ef et ht.continuousAt hz,
    hd.deriv.symm ▸ hg,expansion hd hg ef⟩

theorem small {δ : ℝ} (hd : 0 < δ) : ∀ᶠ s in 𝓝[>] (0:ℝ),
    Orbit (s^2) (s*r s) (τ (s,r s)) ∧ ∀ t, ‖solutionAt (s^2) (s*r s) t‖ < δ := by
  filter_upwards [h.repels,nhdsWithin_le_nhds h.closed,
    nhdsWithin_le_nhds (h.param_limit.eventually (trace_small hd)),
    nhdsWithin_le_nhds (h.period_limit.eventually (gt_mem_nhds (lt_add_one period)))]
    with s hr hc hb ht
  have ho := orbit_of_repels hr
  refine ⟨ho,fun t => ?_⟩
  obtain ⟨u,hu,he⟩ := PeriodRegion.period_image ho.positive ho.periodic 0 (mem_range_self t)
  rw [zero_add] at hu
  have hd' := domain_mono_time hc.2.1 (Icc_subset_uIcc hu)
  have htr := (reaches_trace (s,r s) hd' hu.1).flow_eq (analytic_gap (s^2))
  rw [← he]
  change ‖flow univ (gap (s^2)) (line (s*r s),u)‖ < δ
  exact (congrArg norm htr).trans_lt (hb u ⟨hu.1,hu.2.trans ht.le⟩)

end Family
end CQL.Repelling
