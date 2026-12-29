module

public import CQL.PeriodRegion.Axes

/-!
# A section at a regular point of a periodic solution

Use the actual first time of return to the local section. Uniqueness
makes it a period on the whole time axis. The absence of earlier
section visits excludes all intermediate returns to the base point.
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter AnalyticFlow
open scoped Topology

variable {γ : ℝ → Plane} {F : Plane → Plane} {D : Set Plane}
  {L : ℝ → Plane} {u p : ℝ}

theorem cut_of_axis (h : Entire D F γ)
    (ht : TransverseAxis F (γ 0) L u) (hp : 0 < p) (hper : Function.Periodic γ p)
    (hn : ∀ t ∈ Ioo 0 p, γ t ≠ γ 0) :
    ∃ (φ : Plane → ℂ) (a c : ℝ), Cut γ φ a c L u := by
  obtain ⟨hl,hu,φ,hc,hi,hz,he,hd⟩ := chart_exists ht (h.derivative 0)
  have heq : ∀ t ∈ Ioo 0 p, (φ ∘ γ) t ≠ 0 :=
    fun t ht h0 => hn t ht (hi (h0.trans hz.symm))
  obtain ⟨a,b,hb⟩ := crossing_exists (hc.comp h.continuous) hp (hper.comp φ) hz hd heq
  exact ⟨φ,a,a+p,⟨h.continuous,hc,hi,le_add_of_nonneg_right hp.le,hper a,
    period_image hp hper a⟩,hl,hu,he,b,hb⟩

structure Section (D : Set Plane) (F : Plane → Plane) (γ : ℝ → Plane) where
  line : ℝ → Plane
  u : ℝ
  axis : TransverseAxis F (γ 0) line u
  τ : ℝ → ℝ
  P : ℝ → ℝ
  W : Set Plane
  isOpen : IsOpen W
  point : γ 0 ∈ W
  subset : W ⊆ D
  fixed : P u = u
  time : AnalyticAt ℝ τ u
  analytic : AnalyticAt ℝ P u
  alternative : DisplacementAlternative P u
  returns : ∀ᶠ r in 𝓝 u, line r ∈ W ∧ 0 < τ r ∧ line (P r) ∈ W ∧
    Reaches D F (line r) (τ r) (line (P r)) ∧
    ∀ s ∈ Ioo 0 (τ r), flow D F (line r, s) ∉ W ∩ range line
  φ : Plane → ℂ
  a : ℝ
  c : ℝ
  cut : Cut γ φ a c line u

theorem section_exists (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (h : Entire D F γ) (hp : 0 < p) (hper : Function.Periodic γ p)
    (hn : ∃ t s, γ t ≠ γ s) : Nonempty (Section D F γ) := by
  obtain ⟨hr,hv⟩ := periodic_return_data hF h.mem h.curve hper hn 0
  obtain ⟨l,u,τ,P,W,hl,ho,hw,hs,ht,hp',ha,hb,_,hc,he⟩ := planar_first_return hD hF hr hp hv
  obtain ⟨_,hu,_,_,_,_,_⟩ := chart_exists hl (h.derivative 0)
  have hj := he.self_of_nhds
  rw [hp',hu] at hj
  have hn' : ∀ t ∈ Ioo 0 (τ u), γ t ≠ γ 0 := by
    intro t ht' heq
    have hr' : Reaches D F (γ 0) t (γ t) := by simpa using h.run 0 t
    apply hj.2.2.2.2 t ht'
    rw [hr'.flow_eq hF,heq]
    exact ⟨hw,u,hu⟩
  obtain ⟨φ,a,c,hcut⟩ := cut_of_axis h hl ht.1 (h.periodic_of_return hF hj.2.2.2.1) hn'
  exact ⟨⟨l,u,hl,τ,P,W,ho,hw,hs,hp',ha,hb,hc,he,φ,a,c,hcut⟩⟩

end CQL.PeriodRegion
