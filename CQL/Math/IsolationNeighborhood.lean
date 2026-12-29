module

public import CQL.Math.UniformIsolation
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Isolation for nearby fields

December C.2. Only first derivatives in an open neighborhood of the
benchmark point enter this step. The perturbed set itself may have
empty interior, including when it lies in an affine hyperplane.
-/

@[expose] public section
noncomputable section
namespace CQL.Isolation
open Filter Set Metric
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*} {l : Filter ι} {U : Set E} {F : E → E} {G : ι → E → E}

/-- Perturbed compact invariant sets in the same sufficiently small ball
are singletons if nonempty. This conclusion needs no differentiability
of the perturbation with respect to the parameter. -/
theorem neighborhood {p : E} (hu : U ∈ 𝓝 p) (hF : ContDiffAt ℝ 1 F p)
    (ha : ∀ z ∈ (fderiv ℝ F p).toLinearMap.charpoly.aroots ℂ, z.re ≠ 0)
    (hg : ∀ i, ∀ x ∈ U, DifferentiableAt ℝ (G i) x)
    (hc : ∀ D ⊆ U, IsCompact D → ∀ ε > (0:ℝ), ∀ᶠ i in l,
      ∀ x ∈ D, ‖fderiv ℝ (G i) x - fderiv ℝ F x‖ < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in l, ∀ K ⊆ ball p r, IsCompact K →
      TangentOn (G i) K → K.Subsingleton := by
  obtain ⟨δ,hd,h⟩ := isolation _ ha
  have hd' := half_pos hd
  have hh : ∀ᶠ x in 𝓝 p, ‖fderiv ℝ F x - fderiv ℝ F p‖ < δ / 2 := by
    simpa only [dist_eq_norm] using
      (hF.continuousAt_fderiv (by simp)).tendsto.eventually (ball_mem_nhds _ hd')
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hu hh)
  have hr' := half_pos hr
  have hsub : closedBall p (r / 2) ⊆ ball p r := closedBall_subset_ball (half_lt_self hr)
  have hU : closedBall p (r / 2) ⊆ U := fun _ hx => (hs (hsub hx)).1
  refine ⟨r / 2,hr',?_⟩
  filter_upwards [hc _ hU (isCompact_closedBall _ _) _ hd'] with i hi
  intro K hk hK ht
  apply h hK ht
  intro x hx y hy
  have H (a) (ha : a ∈ closedBall p (r / 2)) :
      ‖fderiv ℝ (G i) a - fderiv ℝ F p‖ ≤ δ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ F a) _).trans
      ((add_le_add (hi a ha).le (hs (hsub ha)).2.le).trans (add_halves δ).le)
  exact (convex_closedBall p (r / 2)).norm_image_sub_le_of_norm_fderiv_le'
    (fun a h => hg i a (hU h)) H
    (ball_subset_closedBall (hk hy)) (ball_subset_closedBall (hk hx))

end CQL.Isolation
