module

public import CQL.TransverseEscape.Approximate
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Compactness of the graphs and their derivatives

December 24, Appendix A, lines 2585–2591.
Pass to pointwise limits along one ultrafilter. Each value and each
linear map lies in a fixed compact ball in a finite-dimensional space.
The uniform Taylor estimate identifies the limiting linear map as the
derivative of the limiting graph.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter
open scoped Topology

variable {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable {ι : Type*}

theorem apply_limit {l : Filter ι} {D : ι → Z →L[ℝ] U} {d : Z →L[ℝ] U}
    {X : ι → Z} {x : Z} (hd : Tendsto D l (𝓝 d)) (hx : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => D i (X i)) l (𝓝 (d x)) := by
  have hh : Continuous (fun t : (Z →L[ℝ] U) × Z => t.1 t.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hh.tendsto (d, x)).comp (hd.prodMk_nhds hx)

theorem bounded_limit [FiniteDimensional ℝ U] {l : Ultrafilter ι} {X : ι → U}
    {a : ℝ} (hb : ∀ᶠ i in (l : Filter ι), ‖X i‖ ≤ a) :
    ∃ x, Tendsto X (l : Filter ι) (𝓝 x) := by
  have hm : Metric.closedBall (0 : U) a ∈ l.map X := by
    rw [Ultrafilter.mem_map]
    change ∀ᶠ i in (l : Filter ι), X i ∈ Metric.closedBall (0 : U) a
    simpa only [Metric.mem_closedBall, dist_zero_right] using hb
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall (0 : U) a).ultrafilter_le_nhds' _ hm
  exact ⟨x, hx⟩

theorem derivative_of_remainder {φ : Z → U} {D : Z →L[ℝ] U} {x : Z}
    {M : ℝ} (hr : ∀ y, ‖φ y - φ x - D (y-x)‖ ≤ M*‖y-x‖^2) :
    HasFDerivAt φ D x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have ht : Tendsto (fun y : Z => M*‖y‖) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun y : Z => y) (𝓝 0) (𝓝 0)).norm.const_mul M
  filter_upwards [ht.eventually (gt_mem_nhds hc)] with y hy
  have he := hr (x+y)
  rw [add_sub_cancel_left, sq, ← mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_of_lt hy) (norm_nonneg _))

/-- The same ultrafilter is used at every initial state, for values and derivatives. -/
theorem compact_graph [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z]
    {l : Ultrafilter ι} {X : ι → Z → U} {M V : ℝ} (hm : 0 ≤ M)
    (hc : ∀ᶠ i in (l : Filter ι), Candidate (X i) M V) :
    ∃ φ : Z → U, Candidate φ M V ∧
      (∀ z, Tendsto (fun i => X i z) (l : Filter ι) (𝓝 (φ z))) ∧
      (∀ z, Tendsto (fun i => fderiv ℝ (X i) z) (l : Filter ι) (𝓝 (fderiv ℝ φ z))) := by
  have hv (z : Z) := bounded_limit (X := fun i => X i z) (hc.mono fun _ h => h.size z)
  have hd (z : Z) := bounded_limit (X := fun i => fderiv ℝ (X i) z)
    (hc.mono fun _ h => h.bounds.first z)
  choose φ hφ using hv
  choose D hD using hd
  have hf (x : Z) : HasFDerivAt φ (D x) x := by
    apply derivative_of_remainder (M := M)
    intro y
    have hu := apply_limit (hD x) (tendsto_const_nhds (x := y-x))
    exact le_of_tendsto (((hφ y).sub (hφ x)).sub hu).norm
      (hc.mono fun _ h => h.bounds.taylor hm x y)
  have he (z : Z) : Tendsto (fun i => fderiv ℝ (X i) z) (l : Filter ι)
      (𝓝 (fderiv ℝ φ z)) := by rw [(hf z).fderiv]; exact hD z
  refine ⟨φ, ⟨⟨fun z => (hf z).differentiableAt, ?_, ?_⟩, ?_, ?_, ?_⟩, hφ, he⟩
  · intro z
    exact le_of_tendsto (he z).norm (hc.mono fun _ h => h.bounds.first z)
  · intro x y
    exact le_of_tendsto ((he x).sub (he y)).norm (hc.mono fun _ h => h.bounds.second x y)
  · intro z
    exact le_of_tendsto (hφ z).norm (hc.mono fun _ h => h.size z)
  · exact tendsto_nhds_unique_of_eventuallyEq (hφ 0) tendsto_const_nhds
      (hc.mono fun _ h => h.zero)
  · exact tendsto_nhds_unique_of_eventuallyEq (he 0) tendsto_const_nhds
      (hc.mono fun _ h => h.tangent)

end CQL.TransverseEscape
