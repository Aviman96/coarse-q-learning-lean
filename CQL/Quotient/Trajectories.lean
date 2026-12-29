module

public import CQL.Quotient.Coordinates
public import CQL.Dynamics.NormalizedLimits
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Trajectories of (E.26)

December 24, E.10.1, pp. 101–102, lines 5695–5709 and 5768–5773.
The two directions of the coordinate change hold on arbitrary time sets.
The exponential formula and forward existence use the full forward ray.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL.Cycling.Robust

private theorem fromGaps_deriv {a : ℝ → ℝ} {g : ℝ → ℝ × ℝ}
    {da t : ℝ} {dg : ℝ × ℝ} {I : Set ℝ}
    (ha : HasDerivWithinAt a da I t) (hg : HasDerivWithinAt g dg I t) :
    HasDerivWithinAt (fun s => fromGaps (a s) (g s)) (fromGaps da dg) I t := by
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · exact ha
  · exact ha.add ((hasFDerivAt_fst (𝕜 := ℝ) (p := g t)).comp_hasDerivWithinAt t hg)
  · exact ha.add ((hasFDerivAt_snd (𝕜 := ℝ) (p := g t)).comp_hasDerivWithinAt t hg)

namespace Θ

variable (θ : Θ) {β : Sensitivity} {v : ℝ → Valuation Classes}
  {a : ℝ → ℝ} {g : ℝ → ℝ × ℝ} {I : Set ℝ}

/-- Projection and reconstruction of (E.26), including relative derivatives. -/
theorem normalized_iff_gap (β : Sensitivity) (v : ℝ → Valuation Classes) (I : Set ℝ) :
    IsNormalizedTrajectoryOn θ.tree β v I ↔
      IsIntegralCurveOn (gaps ∘ v) (fun _ => θ.gapField β) I ∧
      ∀ t ∈ I, HasDerivWithinAt (fun s => v s 0) (θ.u - v t 0) I t := by
  constructor
  · intro hv
    constructor
    · intro t ht
      have h := gaps.hasFDerivAt.comp_hasDerivWithinAt t (hv t ht)
      rw [(θ.drift_coordinates β (v t)).1] at h
      exact h
    · intro t ht
      rw [← (θ.drift_coordinates β (v t)).2]
      exact hasDerivWithinAt_pi.mp (hv t ht) 0
  · rintro ⟨hg,ha⟩ t ht
    have h := fromGaps_deriv (ha t ht) (hg t ht)
    simp only [Function.comp_apply, fromGaps_gaps, ← (θ.drift_coordinates β (v t)).1,
      ← (θ.drift_coordinates β (v t)).2] at h
    exact h

theorem lift_gap (hg : IsIntegralCurveOn g (fun _ => θ.gapField β) I)
    (ha : ∀ t ∈ I, HasDerivWithinAt a (θ.u - a t) I t) :
    IsNormalizedTrajectoryOn θ.tree β (fun t => fromGaps (a t) (g t)) I := by
  rw [θ.normalized_iff_gap]
  simpa only [Function.comp_def, gaps_fromGaps, fromGaps_zero] using And.intro hg ha

/-- On the limiting A-coordinate slice any gap trajectory lifts with no error. -/
theorem lift_gap_fixed (hg : IsIntegralCurveOn g (fun _ => θ.gapField β) I) :
    IsNormalizedTrajectoryOn θ.tree β (fromGaps θ.u ∘ g) I :=
  θ.lift_gap (a := fun _ => θ.u) hg (fun t _ => by
    rw [sub_self]
    exact hasDerivWithinAt_const t I _)

theorem lift_gap_exp (hg : IsIntegralCurveOn g (fun _ => θ.gapField β) I) (d : ℝ) :
    IsNormalizedTrajectoryOn θ.tree β
      (fun t => fromGaps (θ.u + d * Real.exp (-t)) (g t)) I := by
  apply θ.lift_gap hg
  intro t _
  apply ((((hasDerivAt_neg' t).exp.const_mul d).const_add θ.u).hasDerivWithinAt).congr_deriv
  ring

theorem first_formula (hv : IsNormalizedTrajectoryOn θ.tree β v (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    v t 0 = θ.u + (v 0 0 - θ.u) * Real.exp (-t) := by
  have h := hv.constant_coord_formula (i := 0) (c := θ.u)
    (fun V => by rw [θ.assessment_eq]; rfl) ht
  rw [mul_comm] at h
  exact (sub_eq_iff_eq_add'.mp h)

theorem first_tendsto (hv : IsNormalizedTrajectoryOn θ.tree β v (Ici 0)) :
    Tendsto (fun t => v t 0) atTop (𝓝 θ.u) := by
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (v 0 0 - θ.u)).const_add θ.u
  simp only [mul_zero,add_zero] at ht
  exact ht.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ he => (θ.first_formula hv he).symm)

/-- Global forward existence and uniqueness on the entire gap plane. -/
theorem gap_forward (β : Sensitivity) (g₀ : ℝ × ℝ) :
    ∃ γ : ℝ → ℝ × ℝ, γ 0 = g₀ ∧ IsIntegralCurveOn γ (fun _ => θ.gapField β) (Ici 0) ∧
      ∀ η, η 0 = g₀ → IsIntegralCurveOn η (fun _ => θ.gapField β) (Ici 0) →
        EqOn η γ (Ici 0) := by
  obtain ⟨v,hv,hd,hu⟩ := exists_unique_normalized_forward θ.tree β (fromGaps θ.u g₀)
  refine ⟨gaps ∘ v, by simp [hv], ((θ.normalized_iff_gap β v _).mp hd).1, ?_⟩
  intro η hη he t ht
  have h := hu _ (by simp [hη]) (θ.lift_gap_fixed he) ht
  simpa only [Function.comp_apply, gaps_fromGaps] using congrArg gaps h

/-- In particular, even a gap trajectory given without a lift is precompact. -/
theorem gap_precompact (hg : IsIntegralCurveOn g (fun _ => θ.gapField β) (Ici 0)) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ MapsTo g (Ici 0) K := by
  let v := fromGaps θ.u ∘ g
  have hv := θ.lift_gap_fixed hg
  refine ⟨_, (isCompact_valuationTrappingBox θ.tree (v 0)).image gaps.continuous, ?_⟩
  intro t ht
  refine ⟨v t, ?_, gaps_fromGaps _ _⟩
  exact IsNormalizedTrajectoryOn.mapsTo_valuationTrappingBox (T := θ.tree) (β := β)
    (hv.mono Icc_subset_Ici_self) (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)

end Θ

end CQL.Cycling.Robust
