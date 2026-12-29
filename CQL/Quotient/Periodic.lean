module

public import CQL.Quotient.PoincareBendixson
public import CQL.Quotient.Limits
public import CQL.Quotient.Ranges

/-!
# Periodic limits under normalized learning

December 24, Proposition E.5, p. 102, lines 5711–5774. A trajectory
off the affine stable line projects to a precompact orbit with regular
omega-limit. The planar classification and the scalar filter identify
its full normalized omega-limit, including all phases of the orbit.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL.Cycling.Robust

/-- All conclusions of E.5 for a specified equilibrium. The initial-value
condition uses the actual global stable set via `GapSourceLine.stable`. -/
structure NormalizedCycle (θ : Θ) (β : Sensitivity) (V : Valuation Classes) : Prop
    extends GapSourceLine θ β V where
  periodic : ∀ v, IsNormalizedTrajectoryOn θ.tree β v (Ici 0) →
    (¬ ∃ d : ℝ, v 0 = fun i => V i + d) →
    ∃ w : ℝ → Valuation Classes, ∃ T > (0 : ℝ), IsNormalizedTrajectoryOn θ.tree β w univ ∧
      Function.Periodic w T ∧ (∃ t s, w t ≠ w s) ∧ realTimeLimits v = range w

/-- Classification on the autonomous plane for every forward solution,
without a specified valuation lift or bounded initial condition. -/
theorem Θ.gap_periodic_limit (θ : Θ) {β : Sensitivity} {V : Valuation Classes}
    (hV : IsSVE θ.tree β V) (hu : ∀ W, IsSVE θ.tree β W → W = V)
    (hs : ∀ z ∈ complexCharacteristicRoots
      (fderiv ℝ (θ.field β) (shares β V)).toLinearMap, 0 < z.re)
    {g} (hg : IsIntegralCurveOn g (fun _ => θ.gapField β) (Ici 0))
    (hne : g 0 ≠ gaps V) :
    ∃ η : ℝ → ℝ × ℝ, ∃ T > (0 : ℝ), IsIntegralCurveOn η (fun _ => θ.gapField β) univ ∧
      Function.Periodic η T ∧ (∃ t s, η t ≠ η s) ∧ realTimeLimits g = range η := by
  obtain ⟨K,hK,hm⟩ := θ.gap_precompact hg
  have hf (x) (_ : x ∈ K) : ContDiffAt ℝ 1 (θ.gapField β) x :=
    (θ.analyticOnNhd_gapField β x trivial).contDiffAt
  obtain ⟨η,T,hT,hd,hper,hn,he⟩ := PlanarLimit.poincare_bendixson hf hK ⟨hm,hg⟩
    (θ.gap_limit_excludes_zero hV hu hs hg hne)
  exact ⟨η,T,hT,fun t _ => (hd t).hasDerivWithinAt,hper,hn,he⟩

theorem Θ.periodic_limit (θ : Θ) {β : Sensitivity} {V : Valuation Classes}
    (hV : IsSVE θ.tree β V) (hu : ∀ W, IsSVE θ.tree β W → W = V)
    (hs : ∀ z ∈ complexCharacteristicRoots
      (fderiv ℝ (θ.field β) (shares β V)).toLinearMap, 0 < z.re)
    {v} (hv : IsNormalizedTrajectoryOn θ.tree β v (Ici 0))
    (hne : ¬ ∃ d : ℝ, v 0 = fun i => V i + d) :
    ∃ w : ℝ → Valuation Classes, ∃ T > (0 : ℝ), IsNormalizedTrajectoryOn θ.tree β w univ ∧
      Function.Periodic w T ∧ (∃ t s, w t ≠ w s) ∧ realTimeLimits v = range w := by
  have hg := ((θ.normalized_iff_gap β v _).mp hv).1
  obtain ⟨η,T,hT,hd,hper,hn,he⟩ := θ.gap_periodic_limit hV hu hs hg
    (fun he => hne ((gaps_eq_iff (v 0) V).mp he))
  exact ⟨_,T,hT,θ.lift_gap_periodic_limit hv hd hper hn he⟩

theorem Θ.normalized_cycle (θ : Θ) {β : Sensitivity} {V : Valuation Classes}
    (hV : IsSVE θ.tree β V) (hu : ∀ W, IsSVE θ.tree β W → W = V)
    (hs : ∀ z ∈ complexCharacteristicRoots
      (fderiv ℝ (θ.field β) (shares β V)).toLinearMap, 0 < z.re) :
    NormalizedCycle θ β V :=
  ⟨θ.gap_source_line hV hu hs, fun _ => θ.periodic_limit hV hu hs⟩

/-- Pointwise transfer preserves the given neighborhood and threshold,
including the endpoint and any additional conditions on that range. -/
theorem normalized_cycle_same_range {U : Set Θ} {b : Sensitivity}
    (h : ∀ θ ∈ U, ∀ β ≥ b, (∃! V, IsSVE θ.tree β V) ∧
      ∀ V, IsSVE θ.tree β V → ∀ z ∈ complexCharacteristicRoots
        (fderiv ℝ (θ.field β) (shares β V)).toLinearMap, 0 < z.re) :
    ∀ θ ∈ U, ∀ β ≥ b, (∃! V, IsSVE θ.tree β V) ∧
      ∀ V, IsSVE θ.tree β V → NormalizedCycle θ β V := by
  intro θ hθ β hβ
  obtain ⟨hu,hs⟩ := h θ hθ β hβ
  exact ⟨hu, fun V hV => θ.normalized_cycle hV (fun _ hw => hu.unique hw hV) (hs V hV)⟩

theorem uniform_normalized_cycle :
    ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧
      ∃ b : Sensitivity, 0 < b ∧ ∀ θ ∈ U, ∀ β ≥ b,
        θ.w < θ.v ∧ θ.t < θ.z ∧ (∃! V, IsSVE θ.tree β V) ∧
        ∀ V, IsSVE θ.tree β V → SourceInstability θ β V ∧ NormalizedCycle θ β V := by
  obtain ⟨U,hU,hplus,b,hb,h⟩ := uniform_gap_source_line
  refine ⟨U,hU,hplus,b,hb,?_⟩
  intro θ hθ β hβ
  obtain ⟨hw,ht,hu,hs⟩ := h θ hθ β hβ
  refine ⟨hw,ht,hu,fun V hV => ⟨(hs V hV).1,(hs V hV).2,?_⟩⟩
  exact fun _ => θ.periodic_limit hV (fun _ hW => hu.unique hW hV)
    (fun z hz => ((hs V hV).1.planar_source z hz).1)

/-- The centered statement has the strict cutoff eight, independently
of every threshold used for the robust perturbation. -/
theorem centered_normalized_cycle (β : Sensitivity) (hb : (8 : ℝ) < β) :
    (∀ V, IsSVE baseTree β V ↔ V = 0) ∧ NormalizedCycle centeredTable β 0 := by
  obtain ⟨hu,hg⟩ := centered_gap_source_line β hb
  refine ⟨hu,hg,fun _ => centeredTable.periodic_limit hg.equilibrium (fun W => (hu W).mp) ?_⟩
  rw [← centeredTable.gap_roots hg.equilibrium]
  exact hg.positive

end CQL.Cycling.Robust
