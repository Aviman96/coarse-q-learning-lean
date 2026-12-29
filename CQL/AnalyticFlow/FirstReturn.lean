module

public import CQL.AnalyticFlow.Transversal

/-!
# First return to a localized section

A transverse hit at a specified positive time need not be the first hit.
When the reference trajectory does not revisit the base point in between,
compactness separates its middle arc from that point, uniformly for nearby
initial data. Local uniqueness at zero and the return then rule out all
earlier positive hits of the small section by trajectories starting on it.
-/

@[expose] public section
noncomputable section

namespace CQL.AnalyticFlow

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {D : Set E} {F : E → E} {x : E} {t : ℝ} {g : E → ℝ}

private theorem avoid_arc (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    {K : Set ℝ} (hk : IsCompact K)
    (h : ∀ s ∈ K, (x, s) ∈ domain D F ∧ flow D F (x, s) ≠ x) :
    ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ ∀ᶠ z in 𝓝 x, ∀ s ∈ K, flow D F (z, s) ∉ W := by
  let A (p : (E × E) × ℝ) := (p.1.1, p.2)
  let O := {p : (E × E) × ℝ | A p ∈ domain D F ∧ flow D F (A p) ≠ p.1.2}
  have ho : IsOpen O := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro p hp
    have ha : ContinuousAt A p := continuousAt_fst.fst.prodMk continuousAt_snd
    have hf := (analyticOnNhd_flow hD hF (A p) hp.1).continuousAt.comp ha
    exact (ha.eventually ((isOpen_domain hD hF).eventually_mem hp.1)).and
      ((hf.ne_iff_eventually_ne continuousAt_fst.snd).mp hp.2)
  have hs : {(x, x)} ×ˢ K ⊆ O := by
    rintro ⟨p, s⟩ ⟨rfl : p = (x, x), hs⟩
    exact h s hs
  obtain ⟨U, V, hu, _, hx, hv, he⟩ := generalized_tube_lemma isCompact_singleton hk ho hs
  obtain ⟨B, W, hb, hxb, hw, hxw, hsub⟩ := mem_nhds_prod_iff'.mp
    (hu.mem_nhds (hx (mem_singleton (x, x))))
  refine ⟨W, hw, hxw, ?_⟩
  filter_upwards [hb.eventually_mem hxb] with z hz
  intro s hs hm
  exact (he (show ((z, flow D F (z, s)), s) ∈ U ×ˢ V from ⟨hsub ⟨hz, hm⟩, hv hs⟩)).2 rfl

/-- A genuine first return on a sufficiently small section, conditional only
on the base orbit having no prior return to its initial point. This does
not require a uniform lower bound on periods of other orbits. -/
theorem analytic_first_return (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (h : Reaches D F x t x) (ht : 0 < t)
    (hmin : ∀ s ∈ Ioo 0 t, flow D F (x, s) ≠ x)
    (hg : AnalyticAt ℝ g x) (hz : g x = 0) (hne : fderiv ℝ g x (F x) ≠ 0) :
    ∃ (τ : E → ℝ) (W : Set E), IsOpen W ∧ x ∈ W ∧ W ⊆ D ∧ τ x = t ∧
      AnalyticAt ℝ τ x ∧ flow D F (x, τ x) = x ∧
      AnalyticAt ℝ (fun z => flow D F (z, τ z)) x ∧
      ∀ᶠ z in 𝓝 x, 0 < τ z ∧ Reaches D F z (τ z) (flow D F (z, τ z)) ∧
        flow D F (z, τ z) ∈ W ∧ g (flow D F (z, τ z)) = 0 ∧
        (g z = 0 → ∀ s ∈ Ioo 0 (τ z), flow D F (z, s) ∈ W → g (flow D F (z, s)) ≠ 0) := by
  obtain ⟨τ, U, V, hu, hx, hv, hy, hvp, hτ, he, ha, hb, hw⟩ :=
    analytic_return hD hF h ht hg hz hne
  obtain ⟨σ, _, _, _, _, _, hσ⟩ := analytic_hit hD hF (Reaches.zero F h.start) hg hz hne
  obtain ⟨A, B, ho, hm, hp, hn, hs⟩ := mem_nhds_prod_iff'.mp hσ
  let K := Icc 0 t ∩ (B ∪ V)ᶜ
  have hk : IsCompact K := isCompact_Icc.inter_right (hp.union hv).isClosed_compl
  have hk' : ∀ s ∈ K, (x, s) ∈ domain D F ∧ flow D F (x, s) ≠ x := by
    intro s hsk
    refine ⟨domain_mono_time h.mem_domain (Icc_subset_uIcc hsk.1), hmin s ?_⟩
    exact ⟨lt_of_le_of_ne hsk.1.1 (fun e => hsk.2 (Or.inl (e ▸ hn))),
      lt_of_le_of_ne hsk.1.2 (fun e => hsk.2 (Or.inr (e.symm ▸ hy)))⟩
  obtain ⟨W, hwo, hxw, hav⟩ := avoid_arc hD hF hk hk'
  obtain ⟨l, r, htr, hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hv.mem_nhds hy)
  have hc : Tendsto τ (𝓝 x) (𝓝 t) := hτ ▸ (ha x hx).continuousAt.tendsto
  have hc' : Tendsto (fun z => flow D F (z, τ z)) (𝓝 x) (𝓝 x) := by
    simpa only [he] using (hb x hx).continuousAt.tendsto
  refine ⟨τ, W ∩ D, hwo.inter hD, ⟨hxw, h.start⟩, inter_subset_right, hτ,
    ha x hx, he, hb x hx, ?_⟩
  filter_upwards [hu.eventually_mem hx, ho.eventually_mem hm, hav, hc (Iio_mem_nhds htr.2),
    hc' (hwo.mem_nhds hxw)] with z hzU hzA hav hzr hzw
  obtain ⟨hvz, hreach, hzero, hiff⟩ := hw z hzU
  refine ⟨hvp hvz, hreach, ⟨hzw, hreach.finish⟩, hzero, ?_⟩
  intro hgz s hs' hsw hgs
  by_cases hsV : s ∈ V
  · exact hs'.2.ne ((hiff s hsV).2.mp hgs).symm
  by_cases hsB : s ∈ B
  · have h₀ := hs (show (z, (0 : ℝ)) ∈ A ×ˢ B from ⟨hzA, hn⟩)
    have h₁ := hs (show (z, s) ∈ A ×ˢ B from ⟨hzA, hsB⟩)
    have hσz : σ z = 0 := h₀.2.mp (by rw [flow_zero hF hreach.start, hgz])
    exact hs'.1.ne (hσz.symm.trans (h₁.2.mp hgs))
  have hst : s ≤ t := le_of_not_gt fun hts =>
    hsV (hr ⟨htr.1.trans hts, hs'.2.trans hzr⟩)
  exact hav s ⟨⟨hs'.1.le, hst⟩, fun h => h.elim hsB hsV⟩ hsw.1

/-- From any positive transverse return, select the least positive visit to
the initial point. This supplies the time to use in `analytic_first_return`. -/
theorem least_return (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (h : Reaches D F x t x) (ht : 0 < t)
    (hg : AnalyticAt ℝ g x) (hz : g x = 0) (hne : fderiv ℝ g x (F x) ≠ 0) :
    ∃ b ∈ Ioc 0 t, Reaches D F x b x ∧ ∀ s ∈ Ioo 0 b, flow D F (x, s) ≠ x := by
  obtain ⟨σ, hσ, _, _, _, _, hw⟩ := analytic_hit hD hF (Reaches.zero F h.start) hg hz hne
  have hc : ContinuousAt (fun s : ℝ => (x, s)) 0 := continuousAt_const.prodMk continuousAt_id
  have hiso : ∀ᶠ s in 𝓝 (0 : ℝ), flow D F (x, s) = x → s = 0 := by
    filter_upwards [hc.eventually hw] with s hs
    intro he
    have hh : σ x = s := hs.2.mp (by rw [he, hz])
    exact hh.symm.trans hσ
  obtain ⟨V, hv, ho, hzv⟩ := eventually_nhds_iff.mp hiso
  let f (s : ℝ) := flow D F (x, s)
  have hc' : ContinuousOn f (Icc 0 t) := fun s hs =>
    (hasDerivAt_flow hD hF (domain_mono_time h.mem_domain (Icc_subset_uIcc hs))).continuousAt.continuousWithinAt
  have hk : IsCompact (Icc 0 t ∩ f ⁻¹' {x} ∩ Vᶜ) :=
    (isCompact_Icc.of_isClosed_subset
      (hc'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left).inter_right ho.isClosed_compl
  obtain ⟨b, hb⟩ := hk.exists_isLeast
    ⟨t, ⟨⟨ht.le, le_rfl⟩, h.flow_eq hF⟩, fun hv' => ht.ne' (hv t hv' (h.flow_eq hF))⟩
  have hb' : b ∈ Ioc 0 t := ⟨lt_of_le_of_ne hb.1.1.1.1
    (fun e => hb.1.2 (e ▸ hzv)), hb.1.1.1.2⟩
  have he : flow D F (x, b) = x := hb.1.1.2
  have hr : Reaches D F x b (flow D F (x, b)) :=
    reaches_flow (domain_mono_time h.mem_domain (Icc_subset_uIcc hb.1.1.1))
  rw [he] at hr
  refine ⟨b, hb', hr, ?_⟩
  intro s hs hsx
  exact hs.2.not_ge (hb.2 ⟨⟨⟨hs.1.le, hs.2.le.trans hb'.2⟩, hsx⟩,
    fun hsv => hs.1.ne' (hv s hsv hsx)⟩)

end CQL.AnalyticFlow
