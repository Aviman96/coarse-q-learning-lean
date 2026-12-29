module

public import CQL.Equilibrium.HyperbolicDimensions
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import CQL.Equilibrium.RegularOutside
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Continuation of an interior hyperbolic zero

December C.2, lines 3639–3644 and 3676–3678. Work in the model space of
the affine state space. A quantitative inverse theorem in the state variable
allows arbitrary parameter filters and requires no parameter derivative.
-/

@[expose] public section
noncomputable section

namespace CQL.Persistence

open Filter Set Metric
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A positive right inverse bound also works in dimension zero. Choose the
preimage ball radius proportional to the residual at the benchmark. -/
private theorem zeros_of_surjective [CompleteSpace E] {ι : Type*} {l : Filter ι}
    {G : ι → E → E} {p : E} {A : E →L[ℝ] E}
    (hA : A.range = ⊤) (hp : Tendsto (fun i => G i p) l (𝓝 0))
    (happrox : ∀ c : ℝ≥0, 0 < c → ∃ r > (0 : ℝ),
      ∀ᶠ i in l, ApproximatesLinearOn (G i) A (closedBall p r) c) :
    ∃ z : ι → E, Tendsto z l (𝓝 p) ∧ ∀ᶠ i in l, G i (z i) = 0 := by
  obtain ⟨B, hB⟩ := A.exists_nonlinearRightInverse_of_surjective hA
  obtain ⟨c, hc, hcB⟩ := exists_between (inv_pos.mpr (NNReal.coe_pos.mpr hB))
  let a := (B.nnNorm : ℝ)⁻¹ - c
  have ha : 0 < a := sub_pos.mpr hcB
  let d (i : ι) := ‖G i p‖ / a
  have hd : Tendsto d l (𝓝 0) := by simpa [d] using hp.norm.div_const a
  obtain ⟨r, hr, hlin⟩ := happrox ⟨c, hc.le⟩ hc
  have hs : ∀ᶠ i in l, ∃ x ∈ closedBall p (d i), G i x = 0 := by
    filter_upwards [hlin, hd.eventually (gt_mem_nhds hr)] with i hi hir
    have hdi : 0 ≤ d i := div_nonneg (norm_nonneg _) ha.le
    apply hi.surjOn_closedBall_of_nonlinearRightInverse B hdi (closedBall_subset_closedBall hir.le)
    rw [mem_closedBall, dist_zero_left]
    exact (mul_div_cancel₀ _ ha.ne').symm.le
  obtain ⟨z, hz⟩ := Filter.skolem.mp hs
  refine ⟨z, Metric.tendsto_nhds.mpr ?_, hz.mono fun _ hi => hi.2⟩
  intro ε hε
  filter_upwards [hz, hd.eventually (gt_mem_nhds hε)] with i hi hiε
  exact (mem_closedBall.mp hi.1).trans_lt hiε

variable [FiniteDimensional ℝ E]
    {ι : Type*} {l : Filter ι} {U : Set E} {F : E → E} {G : ι → E → E} {p : E}

/-- For C¹ convergence on compact subsets, an interior hyperbolic zero has
a continuation preserving both half-plane counts with algebraic multiplicity. -/
theorem continued_zero
    (hu : U ∈ 𝓝 p) (hF : ContDiffAt ℝ 1 F p) (hz : F p = 0)
    (ha : HyperbolicSpectrum (complexCharacteristicRoots (fderiv ℝ F p).toLinearMap))
    (hg : ∀ i, ∀ x ∈ U, ContDiffAt ℝ 1 (G i) x)
    (hc : ∀ L ⊆ U, IsCompact L → ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ x ∈ L,
      ‖G i x - F x‖ < ε ∧ ‖fderiv ℝ (G i) x - fderiv ℝ F x‖ < ε) :
    ∃ z : ι → E, Tendsto z l (𝓝 p) ∧ ∀ᶠ i in l, G i (z i) = 0 ∧
      HyperbolicSpectrum (complexCharacteristicRoots (fderiv ℝ (G i) (z i)).toLinearMap) ∧
      stableRootCount (complexCharacteristicRoots (fderiv ℝ (G i) (z i)).toLinearMap) =
        stableRootCount (complexCharacteristicRoots (fderiv ℝ F p).toLinearMap) ∧
      unstableRootCount (complexCharacteristicRoots (fderiv ℝ (G i) (z i)).toLinearMap) =
        unstableRootCount (complexCharacteristicRoots (fderiv ℝ F p).toLinearMap) := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let A := fderiv ℝ F p
  have hinj : Function.Injective A.toLinearMap := by
    have hdet := ExpTangent.det_ne_of_hyperbolic _ ha
    rwa [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot] at hdet
  have hA : A.range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj)
  have hp : Tendsto (fun i => G i p) l (𝓝 0) := by
    rw [← hz, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hc {p} (singleton_subset_iff.mpr (mem_of_mem_nhds hu))
      isCompact_singleton ε hε] with i hi
    rw [dist_eq_norm]
    exact (hi p rfl).1
  -- One ball controls every sufficiently small perturbation at this tolerance.
  have hnear (ε : ℝ) (hε : 0 < ε) :
      ∃ r > (0 : ℝ), closedBall p r ⊆ U ∧ ∀ᶠ i in l, ∀ x ∈ closedBall p r,
        dist (fderiv ℝ (G i) x) A < ε := by
    have hcont := hF.continuousAt_fderiv (by simp)
    obtain ⟨r, hr, hr'⟩ := nhds_basis_closedBall.mem_iff.mp
      (inter_mem hu (hcont.preimage_mem_nhds (ball_mem_nhds _ (half_pos hε))))
    have hsub := hr'.trans inter_subset_left
    refine ⟨r, hr, hsub, ?_⟩
    filter_upwards [hc _ hsub (isCompact_closedBall _ _) _ (half_pos hε)] with i hi
    intro x hx
    refine (dist_triangle _ (fderiv ℝ F x) _).trans_lt ?_
    have h₁ := (hi x hx).2
    rw [← dist_eq_norm] at h₁
    exact (add_lt_add h₁ (mem_ball.mp (hr' hx).2)).trans_eq (add_halves ε)
  have happ (c : ℝ≥0) (hc' : 0 < c) : ∃ r > (0 : ℝ),
      ∀ᶠ i in l, ApproximatesLinearOn (G i) A (closedBall p r) c := by
    obtain ⟨r, hr, hsub, hd⟩ := hnear c hc'
    refine ⟨r, hr, ?_⟩
    filter_upwards [hd] with i hi
    intro x hx y hy
    exact (convex_closedBall p r).norm_image_sub_le_of_norm_fderiv_le'
      (fun a ha => (hg i a (hsub ha)).differentiableAt (by simp))
      (fun a ha => by rw [← dist_eq_norm]; exact (hi a ha).le) hy hx
  obtain ⟨z, ht, hzero⟩ := zeros_of_surjective hA hp happ
  have hder : Tendsto (fun i => fderiv ℝ (G i) (z i)) l (𝓝 A) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨r, hr, _, hd⟩ := hnear ε hε
    filter_upwards [hd, ht.eventually (closedBall_mem_nhds p hr)] with i hi hzi
    exact hi _ hzi
  exact ⟨z, ht, hzero.and (hder.eventually (Regularity.Continuation.operator_dimensions A ha))⟩

end CQL.Persistence
