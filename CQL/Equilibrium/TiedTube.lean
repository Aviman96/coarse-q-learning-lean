module

public import CQL.Equilibrium.TiedTubeRates

/-! December 24, line 634 and Appendix B.6, lines 3452–3464,
physical pp. 16–17 and 69–70. Conditional distributions along the shrinking
tube and the corresponding limits at nearby smooth equilibria. -/

@[expose] public section
noncomputable section
open Filter
open scoped BigOperators Topology
namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S}
  {a : Selector T.support} {u : Valuation S} {r η C A : ℝ}

/-- The tail is uniform in the whole tube, including its boundary, all classes,
all pairs of closest menus and every pair of tied winners. -/
theorem TiedBounds.tube_limits (h : TiedBounds T u a r η C)
    (ha : IsStrictSelector T.support u a) (hA : 0 < A) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ β : Sensitivity in atTop, ∀ v ∈ Metric.closedBall u r,
      (∀ i ∈ WinningClasses a, |v i - u i| ≤ A * Real.exp (-((β : ℝ) * η))) →
      (∀ s : S, (∑ ω ∈ menusFor T.support s,
        |conditionalWeight T β v s ω - closestMenuWeight T u s ω|) < ε) ∧
      (∀ s : S, ∀ ω ∈ closestMenus T u s, ∀ ν ∈ closestMenus T u s,
        |logit β v ω.val s / logit β v ν.val s - 1| < ε) ∧
      (∀ i ∈ WinningClasses a, ∀ j ∈ WinningClasses a,
        u i = u j → |(β : ℝ) * (v i - v j)| < ε) := by
  obtain ⟨K, _, bounds⟩ := h.tube_estimates ha hA
  filter_upwards [bounds, (tendsto_tube_rate h.rate_pos K).eventually_lt_const hε] with β hb he
  intro v hv hw
  obtain ⟨weight, ratio, gap⟩ := hb v hv hw
  exact ⟨fun s => (weight s).trans_lt he, fun s ω hω ν hν => (ratio s ω hω ν hν).trans_lt he,
    fun i hi j hj hij => (gap i hi j hj hij).trans_lt he⟩

/-- Every nearby fixed point belongs to the tube with width C. The center
coordinate equals its average payoff in its won menus. -/
theorem TiedBounds.sve_winner (h : TiedBounds T u a r η C)
    (ha : IsStrictSelector T.support u a) (he : u ∈ veSet T)
    {β : Sensitivity} (hβ : 1 ≤ β) {v : Valuation S} (hv : v ∈ Metric.closedBall u r)
    (hfix : IsSVE T β v) (i : S) (hi : i ∈ WinningClasses a) :
    closestAssessment T u i = u i ∧ |v i - u i| ≤ C * Real.exp (-((β : ℝ) * η)) := by
  exact ⟨ha.closestAssessment_eq_of_winner he hi,
    (congrFun hfix i).symm ▸ h.pin β hβ v hv i hi⟩

/-- The probability target for a winning class is supported on exactly its
won menus. In particular these menus have total closest weight one. -/
theorem IsStrictSelector.sum_closestMenuWeight_won (ha : IsStrictSelector T.support u a)
    (s : S) (hs : s ∈ WinningClasses a) :
    ∑ ω ∈ (menusFor T.support s).filter (fun ω => (a ω).val = s),
      closestMenuWeight T u s ω = 1 := by
  rw [← sum_closestMenuWeight T u s]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro ω hω hnot
  have hc : ω ∉ closestMenus T u s :=
    fun hw => hnot (Finset.mem_filter.mpr ⟨hω, (ha.closest_iff_wins_of_winner hs ω).mp hw⟩)
  exact ite_eq_right hc

/-- For any converging family of nearby fixed points at diverging sensitivity,
the limiting weights are the original menu masses conditioned on the full
closest set. This includes the case of several distinct minimizing labels.
The same limits hold on sequences and on the full sensitivity filter. -/
theorem IsStrictSelector.tied_sve_limits (ha : IsStrictSelector T.support u a)
    (he : u ∈ veSet T) {ι : Type*} {l : Filter ι} {b : ι → Sensitivity} {z : ι → Valuation S}
    (hb : Tendsto b l atTop) (hz : Tendsto z l (𝓝 u))
    (hfix : ∀ᶠ j in l, IsSVE T (b j) (z j)) :
    (∀ (s : S) (ω : Menu T.support), Tendsto (fun j => conditionalWeight T (b j) (z j) s ω)
      l (𝓝 (closestMenuWeight T u s ω))) ∧
    (∀ s : S, ∀ ω ∈ closestMenus T u s, ∀ ν ∈ closestMenus T u s,
      Tendsto (fun j => logit (b j) (z j) ω.val s / logit (b j) (z j) ν.val s) l (𝓝 1)) ∧
    (∀ i ∈ WinningClasses a, ∀ k ∈ WinningClasses a, u i = u k →
      Tendsto (fun j => (b j : ℝ) * (z j i - z j k)) l (𝓝 0)) ∧
    (∀ s ∈ WinningClasses a,
      Tendsto (fun j => ∑ ω ∈ (menusFor T.support s).filter (fun ω => (a ω).val = s),
        conditionalWeight T (b j) (z j) s ω) l (𝓝 1)) := by
  obtain ⟨r, η, C, h⟩ := ha.tied_estimates he
  have ready : ∀ᶠ j in l, z j ∈ Metric.closedBall u r ∧
      ∀ i ∈ WinningClasses a, |z j i - u i| ≤ C * Real.exp (-((b j : ℝ) * η)) := by
    filter_upwards [hz.eventually (Metric.closedBall_mem_nhds u h.radius_pos),
      hb.eventually_ge_atTop 1, hfix] with j hj hβ hf
    exact ⟨hj, fun i hi => (h.sve_winner ha he hβ hj hf i hi).2⟩
  have close (ε : ℝ) (hε : 0 < ε) :=
    ((hb.eventually (h.tube_limits ha h.const_pos ε hε)).and ready).mono
      fun j hj => hj.1 (z j) hj.2.1 hj.2.2
  have weights (s : S) (ω : Menu T.support) :
      Tendsto (fun j => conditionalWeight T (b j) (z j) s ω)
        l (𝓝 (closestMenuWeight T u s ω)) := by
    by_cases hw : ω ∈ menusFor T.support s
    · apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [close ε hε] with j hj
      rw [Real.dist_eq]
      exact (Finset.single_le_sum
        (f := fun ν => |conditionalWeight T (b j) (z j) s ν - closestMenuWeight T u s ν|)
        (fun _ _ => abs_nonneg _) hw).trans_lt (hj.1 s)
    · have hnot : s ∉ ω.val := mt mem_menusFor.mpr hw
      have hc : ω ∉ closestMenus T u s := fun hω => hw (Finset.mem_filter.mp hω).1
      simpa only [conditionalWeight_of_notMem T _ _ s hnot, closestMenuWeight, ite_eq_right hc]
        using (tendsto_const_nhds (x := (0 : ℝ)) (f := l))
  refine ⟨weights, ?_, ?_, ?_⟩
  · intro s ω hω ν hν
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [close ε hε] with j hj
    rw [Real.dist_eq]
    exact hj.2.1 s ω hω ν hν
  · intro i hi k hk hik
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [close ε hε] with j hj
    rw [Real.dist_eq, sub_zero]
    exact hj.2.2 i hi k hk hik
  · intro s hs
    rw [← ha.sum_closestMenuWeight_won s hs]
    exact tendsto_finsetSum _ fun ω _ => weights s ω

end CQL
