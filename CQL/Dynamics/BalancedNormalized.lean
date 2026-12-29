module

public import CQL.Dynamics.BalancedJointBound
public import CQL.Dynamics.ConstantTargetStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local exponential stability of the normalized equilibrium

December 24, Proposition I.1, physical pp. 148–149, lines 9431–9432
and 9469–9477. This direct proof replaces the historical weights in the
cosh function by the current propensities. Their derivatives along the
normalized motion vanish at the equilibrium. Dissipation therefore holds
in a fixed ball around it. The argument does not assert global attraction.
-/

@[expose] public section
noncomputable section
namespace CQL.Balanced

open Real Set Filter Metric
open scoped Topology

/-- A strict a priori estimate on closed path segments prevents first contact. -/
private theorem stay {f : ℝ → ℝ} {r : ℝ} (hf : ContinuousOn f (Ici 0)) (h0 : f 0 < r)
    (bound : ∀ t ≥ 0, (∀ u ∈ Icc 0 t, f u ≤ r) → f t < r) :
    ∀ t ≥ 0, f t < r := by
  intro t ht
  by_contra! hrt
  let A := Icc 0 t ∩ f ⁻¹' {r}
  have hw : ContinuousOn f (Icc 0 t) := hf.mono Icc_subset_Ici_self
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc ht hw (show r ∈ Icc (f 0) (f t) from ⟨h0.le,hrt⟩)
  have hc : IsCompact A := isCompact_Icc.of_isClosed_subset
    (hw.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨b,⟨hb,hbe⟩,hmin⟩ := hc.exists_isLeast ⟨u,hu,he⟩
  have heq : f b = r := hbe
  apply heq.not_lt (bound b hb.1 ?_)
  intro x hx
  by_contra! hxr
  obtain ⟨y,hy,hye⟩ := intermediate_value_Icc hx.1 (hf.mono Icc_subset_Ici_self)
    (show r ∈ Icc (f 0) (f x) from ⟨h0.le,hxr.le⟩)
  have hby : b ≤ y := hmin ⟨⟨hy.1,hy.2.trans (hx.2.trans hb.2)⟩,hye⟩
  exact hxr.ne' ((congrArg f (hx.2.antisymm (hby.trans hy.2))).trans heq)

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S}
    {β : Sensitivity} {c : ℝ}

private def slope (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) : Valuation S :=
  fderiv ℝ (propensity T β) v (normalizedDrift T β v)

private theorem slope_bound (h : Balanced T c) (β : Sensitivity) :
    ∃ r > 0, ∀ v ∈ closedBall (fun _ => c) r, ∀ s,
      slope T β v s ≤ propensity T β v s / 2 := by
  let p := fun _ : S => c
  have hc : Continuous (slope T β) :=
    ((contDiff_propensity T β).continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk (contDiff_normalizedDrift T β).continuous)
  have he : slope T β p = 0 := by
    rw [slope,(normalizedDrift_eq_zero_iff T β p).mpr (h.isSVE β),map_zero]
  have hev (s : S) : ∀ᶠ v in 𝓝 p, slope T β v s ≤ propensity T β v s / 2 := by
    have hs : Continuous (fun v => slope T β v s) := (continuous_apply s).comp hc
    have hp : Continuous (fun v => propensity T β v s / 2) :=
      ((continuous_apply s).comp (contDiff_propensity T β).continuous).div_const _
    exact ((hs.tendsto p).eventually_lt (hp.tendsto p)
      (by rw [he,Pi.zero_apply]; exact half_pos (propensity_pos T β p s))).mono fun _ hv => hv.le
  exact nhds_basis_closedBall.mem_iff.mp (eventually_all.mpr hev)

private theorem normalized_decay (h : Balanced T c) {v : ℝ → Valuation S}
    (hv : IsNormalizedTrajectoryOn T β v (Ici 0)) {t : ℝ} (ht : 0 ≤ t)
    (hbound : ∀ u ∈ Icc 0 t, ∀ s, slope T β (v u) s ≤ propensity T β (v u) s / 2) :
    energy β c (v t) (propensity T β (v t)) ≤
      exp (-(1/2*t)) * energy β c (v 0) (propensity T β (v 0)) := by
  have hp (u : ℝ) (hu : 0 ≤ u) : HasDerivWithinAt (fun w => propensity T β (v w))
      (slope T β (v u)) (Ici 0) u :=
    (((contDiff_propensity T β).differentiable (by simp) (v u)).hasFDerivAt).comp_hasDerivWithinAt
      u (hv u hu)
  have hd (u : ℝ) (hu : u ∈ Icc 0 t) := h.energy_deriv (β := β) (v := v)
    (x := fun w => propensity T β (v w))
    (hasDerivWithinAt_pi.mp (hv u hu.1)) (hasDerivWithinAt_pi.mp (hp u hu.1)) (fun _ => rfl)
  apply decay ht hd
  intro u hu
  rw [energy,Finset.mul_sum,← Finset.sum_neg_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  let y := (β : ℝ) * (v u s - c)
  have hl := mul_le_mul_of_nonneg_right (hbound u hu s) (sub_nonneg.mpr (one_le_cosh y))
  have hr := mul_le_mul_of_nonneg_left (cosh_dissipation y) (propensity_pos T β (v u) s).le
  dsimp only [y] at hl hr
  linarith only [hl,hr]

/-- A uniform local estimate for every normalized forward trajectory.
At positive sensitivity the proof gives the rate 1/4. -/
theorem normalized_local (h : Balanced T c) (β : Sensitivity) :
    LocallyExponentiallyStable univ (IsNormalizedTrajectoryOn T β) (fun _ => c) := by
  by_cases hb : β = 0
  · subst β
    exact normalized_constantTarget_localExponential h.zero_assessment
  have hβ : 0 < (β : ℝ) := lt_of_le_of_ne β.coe_nonneg
    (Ne.symm (by exact_mod_cast hb : (β : ℝ) ≠ 0))
  let := T.support.nonempty_class
  let p := fun _ : S => c
  obtain ⟨r,hr,hbnd⟩ := h.slope_bound β
  obtain ⟨d,hd,hmin⟩ := propensity_floor T β (isCompact_closedBall p r)
  obtain ⟨K,hK,he⟩ := dist_of_energy (S := S) hβ c r hd
  refine ⟨min r (r/K),lt_min hr (div_pos hr hK),K,hK,1/4,by norm_num,?_⟩
  intro q _ hnear
  obtain ⟨z,hz,hsol,_⟩ := exists_unique_normalized_forward T β q
  refine ⟨⟨z,hz,hsol⟩,fun v h0 hv => ?_⟩
  have hi : dist (v 0) p < r := h0 ▸ hnear.trans_le (min_le_left _ _)
  have hsmall : K * dist (v 0) p < r := by
    rw [h0,mul_comm]
    exact (lt_div_iff₀ hK).mp (hnear.trans_le (min_le_right _ _))
  have estimate (t : ℝ) (ht : 0 ≤ t) (hw : ∀ u ∈ Icc 0 t, dist (v u) p ≤ r) :
      dist (v t) p ≤ K * exp (-(1/4*t)) * dist (v 0) p := by
    refine he _ (propensity T β (v t)) _ (propensity T β (v 0)) _
      (hmin _ (mem_closedBall.mpr (hw t ⟨ht,le_rfl⟩))) (propensity_mem_positiveSimplex T β _) hi.le ?_
    rw [show 2 * -(1/4*t) = -(1/2*t) by ring]
    exact h.normalized_decay hv ht (fun u hu => hbnd _ (mem_closedBall.mpr (hw u hu)))
  have hc : ContinuousOn (fun t => dist (v t) p) (Ici 0) :=
    (show Continuous (fun y => dist y p) from continuous_id.dist continuous_const).comp_continuousOn
      hv.continuousOn
  have hstay : ∀ t ≥ 0, dist (v t) p < r := by
    refine stay hc hi fun t ht hw => (estimate t ht hw).trans_lt (lt_of_le_of_lt ?_ hsmall)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK.le
      (exp_le_one_iff.mpr (by linarith))) dist_nonneg
  intro t ht
  rw [← h0]
  exact estimate t ht (fun u hu => (hstay u hu.1).le)

end CQL.Balanced
