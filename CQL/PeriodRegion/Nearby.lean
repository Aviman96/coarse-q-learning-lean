module

public import CQL.PeriodRegion.Collar
public import CQL.PeriodRegion.Orbit
public import CQL.PeriodRegion.LocalReturn

/-!
# A nearby closed trajectory must meet a fixed point of the return map
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter AnalyticFlow
open scoped Topology

theorem isolated_zero {P : ℝ → ℝ} {a : ℝ} (h : DisplacementAlternative P a) :
    (∀ᶠ r in 𝓝 a, P r = r) ∨ ∀ᶠ r in 𝓝 a, r ≠ a → P r ≠ r := by
  rcases h with h | ⟨hl,hr⟩
  · exact Or.inl h
  have hne {l : Filter ℝ} (h' : (∀ᶠ r in l, P r < r) ∨ (∀ᶠ r in l, r < P r)) :
      ∀ᶠ r in l, P r ≠ r :=
    h'.elim (fun h => h.mono fun _ hr => hr.ne) (fun h => h.mono fun _ hr => hr.ne')
  right
  filter_upwards [eventually_nhdsWithin_iff.mp (hne hl),
    eventually_nhdsWithin_iff.mp (hne hr)] with r h₁ h₂
  exact fun h => h.lt_or_gt.elim (fun h => h₁ h) (fun h => h₂ h)

variable {γ : ℝ → Plane} {F : Plane → Plane} {D : Set Plane}
namespace Section
variable (S : Section D F γ)
include S

theorem step (hF : AnalyticOnNhd ℝ F D) (he : Entire D F γ)
    (hi : ∀ᶠ r in 𝓝 S.u, r ≠ S.u → S.P r ≠ r) :
    ∀ᶠ r in 𝓝 S.u, r ≠ S.u →
      ∃ s t, dist s S.u < dist r S.u ∧ Reaches D F (S.line r) t (S.line s) := by
  have hc : ∀ᶠ r in 𝓝 S.u, ContinuousAt S.P r :=
    S.analytic.eventually_analyticAt.mono fun _ h => h.continuousAt
  obtain ⟨δ,hδ,hr⟩ := Metric.eventually_nhds_iff.mp S.returns
  filter_upwards [hi,S.preserves_sides hF he,local_interval hc,Metric.ball_mem_nhds S.u hδ]
    with r hn hs hcr hd
  intro hne
  have hd' : dist r S.u < δ := hd
  obtain ⟨s,hlt,hp⟩ := closer S.fixed (hn hne) hs
    (fun z hz => (hcr z hz).continuousWithinAt)
  rcases hp with rfl | hp
  · exact ⟨_,_,hlt,(hr hd').2.2.2.1⟩
  have hh := (hr (hlt.trans hd')).2.2.2.1
  rw [hp] at hh
  exact ⟨s,_,hlt,backwards hh⟩

end Section
end CQL.PeriodRegion
