module

public import CQL.PlanarChains.Conclusion
public import CQL.PeriodRegion.Isolation

/-!
# The independent setting of E.6

No menu, ambient probability space or global completeness hypothesis
enters the planar assertion. Only forward orbits from the compact set
are used for internal chains. The results proved here do not require
a separate assumption on enclosed disks.
-/

@[expose] public section
noncomputable section
namespace CQL.ThreeArguments

open Set Filter AnalyticFlow PeriodRegion Persistence
open scoped Topology

variable {F : Plane → Plane} {D K : Set Plane} {Φ : ℝ → Plane → Plane}
  {e : Plane} {γ : ℝ → Plane} {p : ℝ}

theorem no_open_family (h : SourceField D F e) {U : Set Plane} (ho : IsOpen U)
    (hn : U.Nonempty) (hf : ∀ x ∈ U, ∃ γ : ℝ → Plane, ∃ p > (0:ℝ),
      Entire D F γ ∧ Function.Periodic γ p ∧ x ∈ range γ) : False := by
  apply h.no_annulus ho hn
  intro x hx
  obtain ⟨γ,p,hp,hg,hper,t,rfl⟩ := hf x hx
  exact ⟨p,hp,by simpa only [hper t] using hg.run t p⟩

theorem isolated_cycle (h : SourceField D F e)
    (hd : range γ ⊆ D) (hc : IsIntegralCurveOn γ (fun _ => F) univ)
    (hp : 0 < p) (hper : Function.Periodic γ p) (hn : ∃ t s, γ t ≠ γ s) :
    ∃ U, IsOpen U ∧ range γ ⊆ U ∧ U ⊆ D ∧ U ∩ returning D F = range γ ∧
      ∀ η, Entire D F η → (∃ q > (0:ℝ), Function.Periodic η q) →
        (U ∩ range η).Nonempty → range η = range γ :=
  h.isolation ⟨hd,hc⟩ hp hper hn

theorem internal_limit (h : SourceField D F e)
    (hk : IsCompact K) (hn : K.Nonempty) (hd : K ⊆ D)
    (hu : ∀ z ∈ K, Φ 0 z = z ∧ IsIntegralCurveOn (fun t => Φ t z) (fun _ => F) (Ici 0))
    (hc : InternallyChainTransitive Φ K) :
    K = {e} ∨ ∃ γ : ℝ → Plane, ∃ p > (0:ℝ), range γ ⊆ D ∧
      IsIntegralCurveOn γ (fun _ => F) univ ∧ Function.Periodic γ p ∧
      (∃ t s, γ t ≠ γ s) ∧ K = range γ :=
  PlanarChains.classify h hk hn hd hu hc

end CQL.ThreeArguments
