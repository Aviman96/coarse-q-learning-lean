module

public import CQL.Quotient.Trajectories
public import CQL.Quotient.Spectrum
public import CQL.Quotient.NonlinearSource
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The global normalized stable line

December 24, E.5, p. 102, lines 5713–5721 and 5768–5773. For each
initial valuation the forward normalized solution converges to the
source lift precisely when its two gaps are the equilibrium gaps.
The stable solution is explicitly determined on the whole forward ray.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL.Cycling.Robust.Θ

variable (θ : Θ) {β : Sensitivity} {V : Valuation Classes}
  {v : ℝ → Valuation Classes} {g : ℝ → ℝ × ℝ}

theorem gap_repeller (hV : IsSVE θ.tree β V)
    (hs : ∀ z ∈ complexCharacteristicRoots
      (fderiv ℝ (θ.field β) (shares β V)).toLinearMap, 0 < z.re) :
    Nonempty (PlanarSource.Repeller (θ.gapField β) (gaps V)) := by
  apply PlanarSource.repeller_of_source ((θ.sve_iff_gap_zero β V).mp hV).1
    ((θ.analyticOnNhd_gapField β _ trivial).differentiableAt)
  rw [θ.gap_roots hV]
  exact hs

/-- Every solution starting with different gaps eventually stays out of
one fixed neighborhood, even if it started arbitrarily near the source. -/
theorem gap_exit (hV : IsSVE θ.tree β V)
    (hs : ∀ z ∈ complexCharacteristicRoots
      (fderiv ℝ (θ.field β) (shares β V)).toLinearMap, 0 < z.re) :
    ∃ r > (0 : ℝ), ∀ γ, IsIntegralCurveOn γ (fun _ => θ.gapField β) (Ici 0) →
      γ 0 ≠ gaps V → ∀ᶠ t in atTop, r ≤ dist (γ t) (gaps V) := by
  obtain ⟨R⟩ := θ.gap_repeller hV hs
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp R.neighborhood
  refine ⟨r,hr,fun γ hγ hne => ?_⟩
  filter_upwards [R.eventual_exit hγ hne] with t ht
  exact le_of_not_gt fun h => ht.not_gt (hB h)

theorem gap_limit_excludes_zero (hV : IsSVE θ.tree β V)
    (hu : ∀ W, IsSVE θ.tree β W → W = V)
    (hs : ∀ z ∈ complexCharacteristicRoots
      (fderiv ℝ (θ.field β) (shares β V)).toLinearMap, 0 < z.re)
    (hg : IsIntegralCurveOn g (fun _ => θ.gapField β) (Ici 0)) (hne : g 0 ≠ gaps V) :
    ∀ x ∈ realTimeLimits g, θ.gapField β x ≠ 0 := by
  obtain ⟨R⟩ := θ.gap_repeller hV hs
  intro x hx hz
  exact R.not_mem_limits hg hne (((θ.unique_gap_zero hV hu _).mp hz) ▸ hx)

/-- Every signed common shift follows the scalar exponential exactly. -/
theorem line_solution (hV : IsSVE θ.tree β V) (d : ℝ) :
    IsNormalizedTrajectoryOn θ.tree β
      (fun t i => V i + d * Real.exp (-t)) univ := by
  obtain ⟨hzero,ha⟩ := (θ.sve_iff_gap_zero β V).mp hV
  have hc : IsIntegralCurveOn (fun _ => gaps V) (fun _ => θ.gapField β) univ := by
    intro t _
    change HasDerivWithinAt (fun _ => gaps V) (θ.gapField β (gaps V)) univ t
    rw [hzero]
    exact hasDerivWithinAt_const t _ _
  have he (t : ℝ) :
      fromGaps (θ.u + d * Real.exp (-t)) (gaps V) = fun i => V i + d * Real.exp (-t) := by
    rw [← ha]
    funext i
    fin_cases i <;> simp [fromGaps, gaps_apply] <;> ring
  simpa only [he] using θ.lift_gap_exp hc d

theorem line_formula (hV : IsSVE θ.tree β V)
    (hv : IsNormalizedTrajectoryOn θ.tree β v (Ici 0))
    {d : ℝ} (h₀ : v 0 = fun i => V i + d) :
    ∀ t ≥ 0, v t = fun i => V i + d * Real.exp (-t) := by
  have h := normalizedFlow_unique θ.tree β h₀ hv
  have h' := normalizedFlow_unique θ.tree β (p := fun i => V i + d)
    (by simp) ((θ.line_solution hV d).mono (subset_univ (Ici 0)))
  exact fun _ ht => (h ht).trans (h' ht).symm

/-- The convergence criterion is for every forward solution from arbitrary
real valuations. It only uses the source hypothesis at the chosen SVE. -/
theorem stable_iff_shift (hV : IsSVE θ.tree β V)
    (hs : ∀ z ∈ complexCharacteristicRoots
      (fderiv ℝ (θ.field β) (shares β V)).toLinearMap, 0 < z.re)
    (hv : IsNormalizedTrajectoryOn θ.tree β v (Ici 0)) :
    Tendsto v atTop (𝓝 V) ↔ ∃ d : ℝ, v 0 = fun i => V i + d := by
  constructor
  · intro h
    apply (gaps_eq_iff _ _).mp
    by_contra hne
    obtain ⟨R⟩ := θ.gap_repeller hV hs
    apply R.not_mem_limits ((θ.normalized_iff_gap β v _).mp hv).1 hne
    exact ⟨_, tendsto_natCast_atTop_atTop,
      ((gaps.continuous.tendsto V).comp h).comp tendsto_natCast_atTop_atTop⟩
  · rintro ⟨d,h₀⟩
    apply tendsto_pi_nhds.mpr
    intro i
    have he := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul d).const_add (V i)
    simp only [mul_zero,add_zero] at he
    exact he.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht =>
      (congrFun (θ.line_formula hV hv h₀ _ ht) i).symm)

/-- The global stable set of the actual normalized flow equals the entire
affine line in the common-shift direction. -/
theorem stable_line (hV : IsSVE θ.tree β V)
    (hs : ∀ z ∈ complexCharacteristicRoots
      (fderiv ℝ (θ.field β) (shares β V)).toLinearMap, 0 < z.re) :
    {W | Tendsto (fun t => normalizedFlow θ.tree β t W) atTop (𝓝 V)} =
      {W | ∃ d : ℝ, W = fun i => V i + d} := by
  ext W
  simpa only [mem_ofPred_eq, normalizedFlow_zero] using
    θ.stable_iff_shift hV hs (normalizedFlow_trajectory θ.tree β W)

end CQL.Cycling.Robust.Θ
