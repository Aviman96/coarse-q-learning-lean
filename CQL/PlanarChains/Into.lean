module

public import CQL.PlanarChains.Displacement

/-!
# A uniform one-sided return with signed time

If the forward return expands the interval, choose a preimage of
its outer endpoint. Intermediate values on the smaller interval
then supply the reverse step for every starting point. Neither a
nonzero displacement derivative nor a contraction factor is needed.
-/

@[expose] public section
noncomputable section
namespace CQL.PlanarChains
open Set Filter AnalyticFlow PeriodRegion Persistence
open scoped Topology
variable {F : Plane → Plane} {D K : Set Plane} {Φ : ℝ → Plane → Plane}
  {e x y : Plane} {σ t : ℝ} {γ : ℝ → Plane}
variable {S : Section D F γ}
namespace Side
variable (L : Side S)

def cap : ℝ := 2 * L.time 0

theorem cap_pos : 0 < L.cap := mul_pos two_pos L.time_pos

theorem period (hF : AnalyticOnNhd ℝ F D) (hg : Entire D F γ) :
    Function.Periodic γ (L.time 0) := by
  apply hg.periodic_of_return hF
  simpa only [L.path_zero,L.line_zero] using L.return_segment.self_of_nhds

theorem bounded_time :
    ∀ᶠ r in 𝓝 0, L.time r ∈ Icc (L.cap/4) L.cap := by
  have hh : L.time 0 ∈ Ioo (L.cap/4) L.cap := by
    unfold cap
    constructor <;> linarith [L.time_pos]
  exact (L.continuous_time.eventually (isOpen_Ioo.eventually_mem hh)).mono
    fun _ h => Ioo_subset_Icc_self h

/-- A signed step maps the entire wide interval into a smaller one. -/
structure Step (L : Side S) (a b σ : ℝ) : Prop where
  sign : σ = 1 ∨ σ = -1
  nonneg : 0 ≤ b
  smaller : b < a
  reach : ∀ r ∈ Icc 0 a, ∃ q ∈ Icc 0 b, ∃ t ∈ Icc (L.cap/4) L.cap,
    Reaches D F (L.line r) (σ*t) (L.line q)

theorem small_closed {P : ℝ → Prop} (hp : ∀ᶠ r in 𝓝 0, P r) :
    ∀ᶠ a in 𝓝 0, ∀ r ∈ Icc 0 a, P r := by
  obtain ⟨δ,hd,hh⟩ := Metric.eventually_nhds_iff.mp hp
  filter_upwards [gt_mem_nhds hd] with a ha r hr
  apply hh
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hr.1]
  exact hr.2.trans_lt ha

theorem step (H : SourceField D F e) (hg : Entire D F γ) :
    ∀ᶠ a in 𝓝 0, 0 < a → ∃ b σ, L.Step a b σ := by
  have hh := small_closed (L.bounded_time.and L.return_segment)
  have hc := small_closed L.continuous_path
  rcases L.direction H hg with hd | hd
  · filter_upwards [hh,hc,small_closed hd,small_closed (L.positive_path H.analytic hg)]
      with a ha he hs hv hpos
    have hcont : ContinuousOn L.path (Icc 0 a) :=
      fun r hr => (he r hr).continuousWithinAt
    obtain ⟨w,hw,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hpos.le) hcont
    have hlt : L.path w < a := by
      rcases hw.1.eq_or_lt with h | h
      · rwa [← h,L.path_zero]
      exact (hs w hw h).trans_le hw.2
    refine ⟨L.path w,1,Or.inl rfl,hv w hw hw.1,hlt,?_⟩
    intro r hr
    exact ⟨L.path r,⟨hv r hr hr.1,hm hr⟩,L.time r,(ha r hr).1,
      by rw [one_mul]; exact (ha r hr).2⟩
  · filter_upwards [hh,hc,hd] with a ha he hs hpos
    have hcont : ContinuousOn L.path (Icc 0 a) :=
      fun r hr => (he r hr).continuousWithinAt
    obtain ⟨b,hb,hb'⟩ := intermediate_value_Icc hpos.le hcont
      (show a ∈ Icc (L.path 0) (L.path a) from ⟨by rw [L.path_zero]; exact hpos.le,(hs hpos).le⟩)
    have hlt : b < a := lt_of_le_of_ne hb.2 (fun h => (hs hpos).ne' (h ▸ hb'))
    refine ⟨b,-1,Or.inr rfl,hb.1,hlt,?_⟩
    intro r hr
    have sub : Icc 0 b ⊆ Icc 0 a := Icc_subset_Icc_right hb.2
    obtain ⟨q,hq,hq'⟩ := intermediate_value_Icc hb.1 (hcont.mono sub)
      (show r ∈ Icc (L.path 0) (L.path b) by rwa [L.path_zero,hb'])
    obtain ⟨ht,hh'⟩ := ha q (sub hq)
    rw [hq'] at hh'
    exact ⟨q,hq,L.time q,ht,by rw [neg_one_mul]; exact backwards hh'⟩

end Side
end CQL.PlanarChains
