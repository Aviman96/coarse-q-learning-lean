module

public import CQL.Examples.RobustPlane
public import CQL.Dynamics.SufficientCoordinates
public import CQL.Dynamics.TwoMenuJoint
import CQL.Dynamics.FrequencyFilter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The general three-menu filters for arbitrary forward data

December 24, pp. 26–27 and E.2, lines 5368–5427 and 5499.
No initial restriction on the two filtered coordinates is imposed. All
sufficient states have positive frequencies and total mass one.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL.Cycling.Robust.Θ

variable (θ : Θ) {β : Sensitivity} {γ w : ℝ → Joint} {I : Set ℝ} {τ : ℝ}

/-- The two scalar filters, including one-sided derivatives at an endpoint. -/
theorem project_derivWithin (hγ : IsJointTrajectoryOn θ.tree β γ I) (hτ : τ ∈ I) :
    HasDerivWithinAt (θ.project ∘ γ) (shares β (γ τ).1 - θ.project (γ τ)) I τ := by
  have h (s : Classes) := (jointTrajectory_deriv_coords hγ.2 hτ s).2
  have hq := (h 0).div_const θ.a
  have hr := ((h 2).sub_const θ.c).div_const θ.b
  rw [θ.propensity_eq] at hq hr
  apply HasDerivWithinAt.prodMk
  · convert hq using 1
    change (shares β (γ τ).1).1 - (γ τ).2 0 / θ.a =
      (θ.a * (shares β (γ τ).1).1 - (γ τ).2 0) / θ.a
    rw [sub_div, mul_div_cancel_left₀ _ θ.a_pos.ne']
  · convert hr using 1
    change (shares β (γ τ).1).2 - ((γ τ).2 2 - θ.c) / θ.b =
      (θ.c + θ.b * (shares β (γ τ).1).2 - (γ τ).2 2) / θ.b
    field_simp [θ.b_pos.ne']
    ring

private theorem weighted_derivWithin (hγ : IsJointTrajectoryOn θ.tree β γ I)
    (hτ : τ ∈ I) (s : Classes) :
    HasDerivWithinAt (fun t => θ.weighted (θ.project (γ t)) s)
      (rewardMass θ.tree β (γ τ).1 s - θ.weighted (θ.project (γ τ)) s) I τ := by
  have hd := θ.project_derivWithin hγ hτ
  have hq : HasDerivWithinAt (Prod.fst ∘ θ.project ∘ γ)
      ((shares β (γ τ).1).1 - (θ.project (γ τ)).1) I τ :=
    hasFDerivAt_fst.comp_hasDerivWithinAt τ hd
  have hr : HasDerivWithinAt (Prod.snd ∘ θ.project ∘ γ)
      ((shares β (γ τ).1).2 - (θ.project (γ τ)).2) I τ :=
    hasFDerivAt_snd.comp_hasDerivWithinAt τ hd
  rw [θ.rewardMass_eq]
  fin_cases s
  · convert hq.const_mul (θ.a * θ.u) using 1 <;> first | rfl | exact (mul_sub _ _ _).symm
  · convert (((hq.const_sub 1).const_mul θ.a).const_mul θ.v).add
      (((hr.const_sub 1).const_mul θ.b).const_mul θ.w) using 1 <;> try rfl
    dsimp [weighted, X, Y]
    ring
  · convert (hr.const_mul (θ.b * θ.z)).const_add (θ.c * θ.t) using 1 <;> try rfl
    dsimp [weighted]
    ring

theorem discrepancy_derivWithin (hγ : IsJointTrajectoryOn θ.tree β γ I)
    (hτ : τ ∈ I) (s : Classes) :
    HasDerivWithinAt (θ.discrepancy s ∘ γ) (0 - θ.discrepancy s (γ τ)) I τ := by
  have hd := hγ.hasDerivWithinAt_frequency_mul_value hτ s
  rw [mul_comm (propensity _ _ _ _), assessment_mul_propensity] at hd
  convert hd.sub (θ.weighted_derivWithin hγ hτ s) using 1 <;> try rfl
  unfold discrepancy
  ring

theorem discrepancy_exp (hγ : IsJointTrajectoryOn θ.tree β γ (Ici 0))
    (hτ : 0 ≤ τ) (s : Classes) :
    θ.discrepancy s (γ τ) = Real.exp (-τ) * θ.discrepancy s (γ 0) := by
  have h := relaxation_integral_eq (x := θ.discrepancy s ∘ γ) (f := fun _ => 0)
    (fun t ht => (θ.discrepancy_derivWithin hγ ht.1 s).mono Icc_subset_Ici_self)
    continuousOn_const (right_mem_Icc.mpr hτ)
  simpa using h

/-- Literal affine errors in sufficient coordinates, allowing data outside
the region parametrized by positive binary shares. -/
def errors (w : Joint) : Valuation Classes :=
  ![w.2 0 - θ.u * w.1 0, w.2 1 - θ.v * (θ.a - w.1 0) - θ.w * (1 - θ.a - w.1 2),
    w.2 2 - θ.t * θ.c - θ.z * (w.1 2 - θ.c)]

theorem errors_eq (w : Joint) (s : Classes) :
    θ.errors w s = w.2 s - θ.weighted (θ.project (sufficientToJoint w)) s := by
  have ea := θ.a_pos.ne'
  have eb := θ.b_pos.ne'
  fin_cases s <;> dsimp [errors, weighted, project, sufficientToJoint, X, Y]
  · field_simp
  · rw [mul_sub θ.a, mul_sub θ.b, mul_div_cancel₀ _ ea, mul_div_cancel₀ _ eb]
    rw [show (1 : ℝ) - θ.a = θ.b + θ.c by linarith [θ.mass]]
    ring
  · field_simp
    ring

theorem errors_joint {p : Joint} (hp : p ∈ sufficientStateDomain Classes) (s : Classes) :
    θ.errors p s = θ.discrepancy s (sufficientToJoint p) := by
  rw [θ.errors_eq, discrepancy]
  exact congrArg (· - θ.weighted (θ.project (sufficientToJoint p)) s)
    (mul_div_cancel₀ (p.2 s) (hp.1.1 s).ne').symm

theorem errors_exp (hw : IsSufficientTrajectoryOn θ.tree β w (Ici 0)) (hτ : 0 ≤ τ)
    (s : Classes) : θ.errors (w τ) s = Real.exp (-τ) * θ.errors (w 0) s := by
  rw [θ.errors_joint (hw.1 hτ), θ.errors_joint (hw.1 (mem_Ici.mpr le_rfl))]
  exact θ.discrepancy_exp hw.toJoint hτ s

theorem invariant_plane (hw : IsSufficientTrajectoryOn θ.tree β w (Ici 0))
    (h0 : θ.errors (w 0) = 0) (hτ : 0 ≤ τ) : θ.errors (w τ) = 0 := by
  funext s
  rw [θ.errors_exp hw hτ, h0, Pi.zero_apply, mul_zero]

/-- Every admissible forward orbit eventually stays in some compact subset
of the open square. The compact set may depend on the sensitivity and data. -/
theorem project_trapped (hγ : IsJointTrajectoryOn θ.tree β γ (Ici 0)) :
    ∃ L : Set (ℝ × ℝ), IsCompact L ∧ L ⊆ Square ∧ ∀ᶠ t in atTop, θ.project (γ t) ∈ L := by
  obtain ⟨K,hK,_,hγK⟩ := hγ.compact_containment
  have he : ∀ᶠ t in atTop, γ t ∈ K :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ ht => hγK ht
  have h := hγ.isJointChainSet
  have ho := HasCompactJointOrbits.of_invariant h.compact h.domain h.invariant
  have hd : θ.project '' realTimeLimits γ ⊆ Square := by
    rintro _ ⟨p,hp,rfl⟩
    exact θ.project_mem ho hp
  obtain ⟨U,hU,hsub,hcl⟩ := (h.compact.image θ.continuous_project).exists_isOpen_closure_subset
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhdsSet.mpr hd)
  refine ⟨closure U,(isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure
    (hcl.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)), hcl, ?_⟩
  have hp := (hU.preimage θ.continuous_project).mem_nhdsSet.mpr
    (image_subset_iff.mp hsub)
  exact ((tendsto_nhdsSet_realTimeLimits hK he).eventually hp).mono
    fun _ ht => subset_closure ht

theorem sufficient_trapped (hw : IsSufficientTrajectoryOn θ.tree β w (Ici 0)) :
    ∃ L : Set (ℝ × ℝ), IsCompact L ∧ L ⊆ Square ∧
      ∀ᶠ t in atTop, ((w t).1 0 / θ.a, ((w t).1 2 - θ.c) / θ.b) ∈ L :=
  θ.project_trapped hw.toJoint

/-- The two-parameter affine plane, before imposing positivity. -/
def plane (d : ℝ × ℝ) : Joint := (θ.freq d, θ.weighted d)

theorem project_plane (d : ℝ × ℝ) : θ.project (sufficientToJoint (θ.plane d)) = d := by
  apply Prod.ext
  · exact mul_div_cancel_left₀ _ θ.a_pos.ne'
  · change (θ.c + θ.b * d.2 - θ.c) / θ.b = d.2
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ θ.b_pos.ne']

theorem errors_plane (d : ℝ × ℝ) : θ.errors (θ.plane d) = 0 := by
  funext s
  rw [θ.errors_eq, θ.project_plane]
  exact sub_self _

theorem plane_difference {p : Joint} (hp : p ∈ sufficientStateDomain Classes) :
    p - θ.plane (θ.project (sufficientToJoint p)) = ((0 : Valuation Classes), θ.errors p) := by
  apply Prod.ext
  · exact sub_eq_zero.mpr (θ.freq_project ((sufficientToJoint_mem_iff _).mpr hp)).symm
  · funext s
    exact (θ.errors_eq p s).symm

theorem mem_plane_iff {p : Joint} (hp : p ∈ sufficientStateDomain Classes) :
    p ∈ range θ.plane ↔ θ.errors p = 0 := by
  constructor
  · rintro ⟨d,rfl⟩
    exact θ.errors_plane d
  intro h
  have he := θ.plane_difference hp
  rw [h] at he
  exact ⟨_,(sub_eq_zero.mp he).symm⟩

/-- Exact error from the affine point with the same frequencies, even
before entry into the interior binary square. -/
theorem attraction (hw : IsSufficientTrajectoryOn θ.tree β w (Ici 0)) (hτ : 0 ≤ τ) :
    w τ - θ.plane (θ.project (sufficientToJoint (w τ))) =
      Real.exp (-τ) • (w 0 - θ.plane (θ.project (sufficientToJoint (w 0)))) := by
  rw [θ.plane_difference (hw.1 hτ), θ.plane_difference (hw.1 (mem_Ici.mpr le_rfl))]
  refine Prod.ext ?_ ?_
  · exact (smul_zero (Real.exp (-τ)) : _ • (0 : Valuation Classes) = 0).symm
  funext s
  exact θ.errors_exp hw hτ s

/-- The physically admissible plane extends beyond the open square.
Even there, all denominators used by the chart are positive. -/
theorem values_eq_of_freq_pos {p : ℝ × ℝ} (hp : ∀ s, 0 < θ.freq p s) :
    θ.values p = fun s => θ.weighted p s / θ.freq p s := by
  funext s
  fin_cases s
  · refine (eq_div_iff (hp 0).ne').mpr ?_
    change θ.u * (θ.a * p.1) = θ.a * θ.u * p.1
    ring
  · rfl
  · rfl

theorem plane_admissible (p : ℝ × ℝ) :
    θ.plane p ∈ sufficientStateDomain Classes ↔ ∀ s, 0 < θ.freq p s := by
  refine ⟨fun h => h.1.1, fun h => ⟨⟨h,?_⟩,mem_univ _⟩⟩
  change ∑ s, θ.freq p s = 1
  rw [Fin.sum_univ_three]
  dsimp [freq,X,Y]
  linarith [θ.mass]

theorem planar_flow (hγ : IsJointTrajectoryOn θ.tree β γ (Ici 0))
    (h0 : ∀ s, θ.discrepancy s (γ 0) = 0) (hτ : 0 ≤ τ) :
    HasDerivWithinAt (θ.project ∘ γ) (θ.field β (θ.project (γ τ))) (Ici 0) τ := by
  have hv : θ.values (θ.project (γ τ)) = (γ τ).1 := by
    have hpos : ∀ s, 0 < θ.freq (θ.project (γ τ)) s := by
      rw [θ.freq_project (hγ.1 hτ)]
      exact (hγ.1 hτ).2.1
    rw [θ.values_eq_of_freq_pos hpos, θ.freq_project (hγ.1 hτ)]
    funext s
    have e := θ.discrepancy_exp hγ hτ s
    rw [h0,mul_zero] at e
    rw [← sub_eq_zero.mp e, mul_div_cancel_left₀ _ ((hγ.1 hτ).2.1 s).ne']
  rw [field,hv]
  exact θ.project_derivWithin hγ hτ

end CQL.Cycling.Robust.Θ
