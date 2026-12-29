module

public import CQL.AnalyticFlow.Local
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analyticity on the full domain of existence

The property of admitting analytic dependence on a genuine neighborhood
of initial states and times composes along successive signed segments.
Connectedness propagates it from short times along every existing orbit.
-/

@[expose] public section
noncomputable section

namespace CQL.AnalyticFlow

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {D : Set E} {F : E → E} {x : E} {s t : ℝ}

private def Good (D : Set E) (F : E → E) (p : E × ℝ) : Prop :=
  domain D F ∈ 𝓝 p ∧ AnalyticAt ℝ (flow D F) p

private theorem Good.add (h : Good D F (x, s)) (hF : AnalyticOnNhd ℝ F D)
    (h' : Good D F (flow D F (x, s), t)) : Good D F (x, s + t) := by
  let A (p : E × ℝ) := (p.1, s)
  let B (p : E × ℝ) := (flow D F (A p), p.2 - s)
  have ha : AnalyticAt ℝ A (x, s + t) := analyticAt_fst.prod analyticAt_const
  have hb : AnalyticAt ℝ B (x, s + t) :=
    (h.2.comp_of_eq ha rfl).prod (analyticAt_snd.fun_sub analyticAt_const)
  have he : B (x, s + t) = (flow D F (x, s), t) := by simp [B, A]
  have ht : Tendsto B (𝓝 (x, s + t)) (𝓝 (flow D F (x, s), t)) :=
    he ▸ hb.continuousAt.tendsto
  have hm : ∀ᶠ p in 𝓝 (x, s + t), p ∈ domain D F ∧ flow D F p = flow D F (B p) := by
    filter_upwards [ha.continuousAt.tendsto h.1, ht h'.1] with p hp hq
    have hh := flow_add (x := p.1) (s := s) (t := p.2 - s) hF hp hq
    rw [show s + (p.2 - s) = p.2 by ring] at hh
    exact hh
  exact ⟨hm.mono (fun _ hp => hp.1),
    (h'.2.comp_of_eq hb he).congr (hm.mono fun _ hp => hp.2.symm)⟩

private theorem good_of_segment (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    {γ : ℝ → E} (hm : MapsTo γ (uIcc 0 t) D)
    (hd : IsIntegralCurveOn γ (fun _ => F) (uIcc 0 t)) :
    Good D F (γ 0, t) := by
  let P (a b : ℝ) := Good D F (γ a, b - a)
  have near (a : ℝ) (ha : a ∈ uIcc 0 t) : ∀ᶠ b in 𝓝[uIcc 0 t] a, P a b ∧ P b a := by
    have hl := local_flow hD hF (hm ha)
    have hg : ∀ᶠ p in 𝓝 (γ a, (0 : ℝ)), Good D F p :=
      ((hl.mono (fun _ h => h.1)).eventually_nhds).and (hl.mono fun _ h => h.2)
    have hp : Tendsto (fun b => (γ a, b - a)) (𝓝[uIcc 0 t] a) (𝓝 (γ a, (0 : ℝ))) := by
      have h := (continuousWithinAt_const (b := γ a) (s := uIcc 0 t) (x := a)).prodMk
        (continuousWithinAt_id.sub (continuousWithinAt_const (b := a)))
      simpa only [Pi.sub_apply, id_eq, sub_self] using h.tendsto
    have hq : Tendsto (fun b => (γ b, a - b)) (𝓝[uIcc 0 t] a) (𝓝 (γ a, (0 : ℝ))) := by
      simpa only [Pi.sub_apply, id_eq, sub_self] using ((hd.continuousWithinAt ha).prodMk
        ((continuousWithinAt_const (b := a)).sub continuousWithinAt_id)).tendsto
    exact (hp.eventually hg).and (hq.eventually hg)
  have step (a b c : ℝ) (ha : a ∈ uIcc 0 t) (hb : b ∈ uIcc 0 t) (_ : c ∈ uIcc 0 t)
      (hab : P a b) (hbc : P b c) : P a c := by
    have hs := uIcc_subset_uIcc ha hb
    have he := (reaches_of_curve (hm.mono_left hs) (hd.mono hs)).flow_eq hF
    unfold P at hab hbc ⊢
    rw [← he] at hbc
    rw [show c - a = b - a + (c - b) by ring]
    exact hab.add hF hbc
  have h : P 0 t := isPreconnected_uIcc.induction₂' P near step left_mem_uIcc right_mem_uIcc
  simpa only [P, sub_zero] using h

private theorem good (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    {p : E × ℝ} (hp : p ∈ domain D F) : Good D F p := by
  rcases p with ⟨x, t⟩
  obtain ⟨_, γ, he, _, hm, hd⟩ := hp
  change γ 0 = x at he
  subst x
  exact good_of_segment hD hF hm hd

/-- All signed solution segments vary in an open domain of starts and durations. -/
theorem isOpen_domain (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D) :
    IsOpen (domain D F) :=
  isOpen_iff_mem_nhds.mpr fun _ hp => (good hD hF hp).1

/-- Joint real analyticity in the initial state and time, including along
every given finite solution segment in the open domain. -/
theorem analyticOnNhd_flow (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D) :
    AnalyticOnNhd ℝ (flow D F) (domain D F) :=
  fun _ hp => (good hD hF hp).2


/-- The selected flow solves the ODE with an ordinary time derivative,
including at zero and the ends of the originally supplied segment. -/
theorem hasDerivAt_flow (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (ht : (x, t) ∈ domain D F) :
    HasDerivAt (fun s => flow D F (x, s)) (F (flow D F (x, t))) t := by
  have ha : AnalyticAt ℝ (fun s => flow D F (x, s)) t :=
    (analyticOnNhd_flow hD hF _ ht).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hb : ∃ b : ℝ, 0 ≠ b ∧ t ∈ uIcc 0 b ∧ (x, b) ∈ domain D F := by
    by_cases h : 0 = t
    · subst t
      have hh : ∀ᶠ b in 𝓝[≠] (0 : ℝ), (x, b) ∈ domain D F := by
        have hc : ContinuousAt (fun b : ℝ => (x, b)) 0 := continuousAt_const.prodMk continuousAt_id
        exact (hc.eventually ((isOpen_domain hD hF).eventually_mem ht)).filter_mono
          nhdsWithin_le_nhds
      obtain ⟨b, hb, hm⟩ := (eventually_mem_nhdsWithin.and hh).exists
      exact ⟨b, Ne.symm hb, left_mem_uIcc, hm⟩
    · exact ⟨t, h, right_mem_uIcc, ht⟩
  obtain ⟨b, hb, hs, _, γ, hγ, _, hm, hd⟩ := hb
  change γ 0 = x at hγ
  subst x
  have he := eqOn_flow hF hm hd
  have hw : HasDerivWithinAt (fun s => flow D F (γ 0, s))
      (F (flow D F (γ 0, t))) (uIcc 0 b) t := by
    rw [show flow D F (γ 0, t) = γ t from he hs]
    exact (hd t hs).congr_of_mem (fun _ hu => he hu) hs
  have hh := ha.differentiableAt.hasDerivAt
  exact hh.congr_deriv ((uniqueDiffOn_uIcc hb _ hs).eq_deriv _
    hh.hasDerivWithinAt hw)

/-- Throughout every interval in the natural domain the selected solution
stays inside the field domain. -/
theorem solution (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (ht : (x, t) ∈ domain D F) :
    flow D F (x, 0) = x ∧ MapsTo (fun s => flow D F (x, s)) (uIcc 0 t) D ∧
      ∀ s ∈ uIcc 0 t, HasDerivAt (fun r => flow D F (x, r)) (F (flow D F (x, s))) s :=
  ⟨flow_zero hF (reaches_flow ht).start,
    fun _ hs => (reaches_flow (domain_mono_time ht hs)).finish,
    fun _ hs => hasDerivAt_flow hD hF (domain_mono_time ht hs)⟩

/-- All sufficiently close pairs of initial states and times have actual
solutions on the whole intervening interval and an analytic endpoint map. -/
theorem analytic_dependence (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    {γ : ℝ → E} (hm : MapsTo γ (uIcc 0 t) D)
    (hd : IsIntegralCurveOn γ (fun _ => F) (uIcc 0 t)) :
    EqOn (fun s => flow D F (γ 0, s)) γ (uIcc 0 t) ∧
      ∀ᶠ p in 𝓝 (γ 0, t), AnalyticAt ℝ (flow D F) p ∧ flow D F (p.1, 0) = p.1 ∧
        MapsTo (fun s => flow D F (p.1, s)) (uIcc 0 p.2) D ∧
        ∀ s ∈ uIcc 0 p.2, HasDerivAt (fun r => flow D F (p.1, r)) (F (flow D F (p.1, s))) s := by
  have h : (γ 0, t) ∈ domain D F := ⟨γ t, γ, rfl, rfl, hm, hd⟩
  refine ⟨eqOn_flow hF hm hd, ?_⟩
  filter_upwards [(isOpen_domain hD hF).eventually_mem h] with p hp
  exact ⟨analyticOnNhd_flow hD hF p hp, solution hD hF hp⟩

end CQL.AnalyticFlow
