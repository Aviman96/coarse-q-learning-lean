module

public import CQL.PlanarChains.Exclude
public import CQL.PlanarChains.Source

/-!
# Compact internally chain transitive sets in analytic source fields

December E.6. For a nonempty compact set, the internal chain condition
alone forces the requisite forward paths to stay in the set. We use
only actual forward solutions from its points, with no global flow
regularity or backward completeness assumption.
-/

@[expose] public section
noncomputable section
namespace CQL.PlanarChains
open Set Filter AnalyticFlow PeriodRegion Persistence
open scoped Topology
variable {F : Plane → Plane} {D K : Set Plane} {Φ : ℝ → Plane → Plane}
  {e x y : Plane} {σ t : ℝ} {γ : ℝ → Plane}

theorem internal_of_chains (hk : IsCompact K) (hn : K.Nonempty) (hd : K ⊆ D)
    (hu : ∀ z ∈ K, Φ 0 z = z ∧ IsIntegralCurveOn (fun t => Φ t z) (fun _ => F) (Ici 0))
    (hc : InternallyChainTransitive Φ K) : Internal D F K Φ := by
  refine ⟨hk,hn,hd,⟨fun z hz => (hu z hz).1,?_⟩,hc⟩
  intro z hz
  refine ⟨?_,(hu z hz).2⟩
  intro s hs
  change 0 ≤ s at hs
  obtain ⟨n,hpos,u,d,h₀,_,_,he⟩ := hc z hz z hz 1 zero_lt_one (s+1) (by linarith)
  obtain ⟨ht,hh,_⟩ := he 0 hpos
  rw [h₀] at hh
  exact hh s ⟨hs,by linarith⟩

theorem Internal.classify (h : Internal D F K Φ) (H : SourceField D F e) :
    K = {e} ∨ ∃ γ : ℝ → Plane, ∃ p > (0:ℝ), Entire D F γ ∧ Function.Periodic γ p ∧
      (∃ t s, γ t ≠ γ s) ∧ K = range γ := by
  by_cases he : e ∈ K
  · obtain ⟨R⟩ := H.repeller
    exact Or.inl (h.singleton R he)
  obtain ⟨γ,p,hp,hg,hper,hn,hm⟩ := h.has_cycle H he
  obtain ⟨S⟩ := section_exists H.domain H.analytic hg hp hper hn
  obtain ⟨L,R,hr⟩ := both_sides S
  refine Or.inr ⟨γ,p,hp,hg,hper,hn,h.only_cycle H.analytic hg hp hper hm ?_⟩
  intro z hz
  filter_upwards [S.meet H.domain H.analytic hg hz hr] with w hw hwk
  obtain ⟨t,r,hh,ht⟩ := hw
  by_cases hu : r = S.u
  · rw [hu,S.cut.base] at ht
    exact (hg.same_orbit H.analytic ht).mpr (mem_range_self 0)
  rcases hh hu with hl | hr'
  · exact (L.excluded H hg h hm w hwk (L.stays H.analytic hg (backwards ht) hl)).elim
  · exact (R.excluded H hg h hm w hwk (R.stays H.analytic hg (backwards ht) hr')).elim

/-- The internal-chain conclusion of E.6, stated for actual integral curves. -/
theorem classify (H : SourceField D F e) (hk : IsCompact K) (hn : K.Nonempty) (hd : K ⊆ D)
    (hu : ∀ z ∈ K, Φ 0 z = z ∧ IsIntegralCurveOn (fun t => Φ t z) (fun _ => F) (Ici 0))
    (hc : InternallyChainTransitive Φ K) :
    K = {e} ∨ ∃ γ : ℝ → Plane, ∃ p > (0:ℝ), range γ ⊆ D ∧
      IsIntegralCurveOn γ (fun _ => F) univ ∧ Function.Periodic γ p ∧
      (∃ t s, γ t ≠ γ s) ∧ K = range γ := by
  rcases (internal_of_chains hk hn hd hu hc).classify H with h | ⟨γ,p,hp,hg,hper,hn,he⟩
  · exact Or.inl h
  · exact Or.inr ⟨γ,p,hp,hg.mem,hg.curve,hper,hn,he⟩

end CQL.PlanarChains
