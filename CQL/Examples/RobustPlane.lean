module

public import CQL.Examples.RobustTree
public import CQL.Welfare.StatisticFlow
public import CQL.Dynamics.CompleteJointTrajectory
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Compact joint limit sets in the general three-menu system

December 24, lines 5368–5427, 5493–5499 and 6297–6305.
On any compact set made up of complete admissible orbits, the three
affine errors vanish and both historical filters are interior. We work
in (valuation, frequency) coordinates, even off the attracting plane.
-/

@[expose] public section

noncomputable section

open Set Filter

namespace CQL

/-- Only compactness and the existence of complete orbits through every
point will be used. No assertion about their recurrence is built in. -/
structure HasCompactJointOrbits {S : Type*} [Fintype S] [DecidableEq S]
    (T : ReducedTree S) (β : Sensitivity) (K : Set (Valuation S × Valuation S)) : Prop where
  compact : IsCompact K
  through : ∀ p ∈ K, ∃ γ : ℝ → Valuation S × Valuation S, γ 0 = p ∧
    (∀ t, γ t ∈ K) ∧ IsJointTrajectoryOn T β γ univ

namespace HasCompactJointOrbits

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S}
  {β : Sensitivity} {K : Set (Valuation S × Valuation S)}
  {p : Valuation S × Valuation S}

theorem of_invariant (hc : IsCompact K) (hD : K ⊆ jointStateDomain S)
    (hi : ∀ t ≥ 0, jointFlow T β t '' K = K) : HasCompactJointOrbits T β K :=
  ⟨hc, fun _ hp => exists_complete_joint_trajectory hD hi hp⟩

theorem domain (h : HasCompactJointOrbits T β K) : K ⊆ jointStateDomain S := by
  intro z hz
  obtain ⟨γ, rfl, _, hγ⟩ := h.through z hz
  exact hγ.1 (mem_univ 0)

theorem extremum (h : HasCompactJointOrbits T β K)
    {f g : Valuation S × Valuation S → ℝ}
    (hd : ∀ γ, IsJointTrajectoryOn T β γ univ →
      HasDerivAt (f ∘ γ) (g (γ 0) - f (γ 0)) 0)
    (hp : p ∈ K) (he : IsExtrOn f K p) : g p = f p := by
  obtain ⟨γ, rfl, hK, hγ⟩ := h.through p hp
  have hex := he.comp_of_mapsTo (show MapsTo γ univ K from fun t _ => hK t) rfl
  exact sub_eq_zero.mp ((hex.isLocalExtr univ_mem).hasDerivAt_eq_zero (hd γ hγ))

/-- The two inequalities can compare different points of K. -/
theorem bounds (h : HasCompactJointOrbits T β K)
    {f g : Valuation S × Valuation S → ℝ} (hf : Continuous f)
    (hd : ∀ γ, IsJointTrajectoryOn T β γ univ →
      HasDerivAt (f ∘ γ) (g (γ 0) - f (γ 0)) 0)
    (hp : p ∈ K) : (∃ x ∈ K, g x ≤ f p) ∧ ∃ y ∈ K, f p ≤ g y := by
  obtain ⟨x, hx, hmin⟩ := h.compact.exists_isMinOn ⟨p,hp⟩ hf.continuousOn
  obtain ⟨y, hy, hmax⟩ := h.compact.exists_isMaxOn ⟨p,hp⟩ hf.continuousOn
  exact ⟨⟨x, hx, (h.extremum hd hx (.inl hmin)).le.trans (hmin hp)⟩,
    ⟨y, hy, (hmax hp).trans (h.extremum hd hy (.inr hmax)).ge⟩⟩

end HasCompactJointOrbits

namespace Cycling.Robust

abbrev Joint := Valuation Classes × Valuation Classes

namespace Θ

variable (θ : Θ) {β : Sensitivity} {γ : ℝ → Joint} {K : Set Joint} {p : Joint}

/-- The historical coordinates of a joint state. -/
def project (p : Joint) : ℝ × ℝ := (p.2 0 / θ.a, (p.2 2 - θ.c) / θ.b)

theorem continuous_project : Continuous θ.project := by unfold project; fun_prop

theorem freq_project (hp : p ∈ jointStateDomain Classes) : θ.freq (θ.project p) = p.2 := by
  have h := hp.2.2
  rw [Fin.sum_univ_three] at h
  have ha := θ.a_pos.ne'
  have hb := θ.b_pos.ne'
  funext s
  fin_cases s
  · exact mul_div_cancel₀ _ ha
  · change θ.a * (1 - p.2 0 / θ.a) + θ.b * (1 - (p.2 2 - θ.c) / θ.b) = p.2 1
    rw [mul_sub, mul_sub θ.b, mul_div_cancel₀ _ ha, mul_div_cancel₀ _ hb]
    linarith [θ.mass]
  · change θ.c + θ.b * ((p.2 2 - θ.c) / θ.b) = p.2 2
    rw [mul_div_cancel₀ _ hb, add_sub_cancel]

theorem project_deriv (hγ : IsJointTrajectoryOn θ.tree β γ univ) (τ : ℝ) :
    HasDerivAt (θ.project ∘ γ) (shares β (γ τ).1 - θ.project (γ τ)) τ := by
  have h (s : Classes) := (jointTrajectory_deriv_coords hγ.2 (mem_univ τ) s).2.hasDerivAt univ_mem
  have hq := (h 0).div_const θ.a
  have hr := ((h 2).sub_const θ.c).div_const θ.b
  rw [θ.propensity_eq] at hq hr
  apply HasDerivAt.prodMk
  · convert hq using 1
    change (shares β (γ τ).1).1 - (γ τ).2 0 / θ.a =
      (θ.a * (shares β (γ τ).1).1 - (γ τ).2 0) / θ.a
    rw [sub_div, mul_div_cancel_left₀ _ θ.a_pos.ne']
  · convert hr using 1
    change (shares β (γ τ).1).2 - ((γ τ).2 2 - θ.c) / θ.b =
      (θ.c + θ.b * (shares β (γ τ).1).2 - (γ τ).2 2) / θ.b
    field_simp [θ.b_pos.ne']
    ring

theorem project_mem (h : HasCompactJointOrbits θ.tree β K) (hp : p ∈ K) :
    θ.project p ∈ Square := by
  have x := h.bounds (g := fun w => (shares β w.1).1) θ.continuous_project.fst
    (fun _ hγ => hasFDerivAt_fst.comp_hasDerivAt 0 (θ.project_deriv hγ 0)) hp
  have y := h.bounds (g := fun w => (shares β w.1).2) θ.continuous_project.snd
    (fun _ hγ => hasFDerivAt_snd.comp_hasDerivAt 0 (θ.project_deriv hγ 0)) hp
  obtain ⟨⟨u, _, hu⟩, v, _, hv⟩ := x
  obtain ⟨⟨w, _, hw⟩, z, _, hz⟩ := y
  exact ⟨⟨lt_of_lt_of_le (shares_mem β u.1).1.1 hu, lt_of_le_of_lt hv (shares_mem β v.1).1.2⟩,
    ⟨lt_of_lt_of_le (shares_mem β w.1).2.1 hw, lt_of_le_of_lt hz (shares_mem β z.1).2.2⟩⟩

/-- Actual historical reward coordinates minus the affine plane values. -/
def discrepancy (s : Classes) (p : Joint) : ℝ := p.2 s * p.1 s - θ.weighted (θ.project p) s

theorem continuous_discrepancy (s : Classes) : Continuous (θ.discrepancy s) := by
  unfold discrepancy
  fin_cases s <;> dsimp [weighted, project, X, Y] <;> fun_prop

theorem weighted_deriv (hγ : IsJointTrajectoryOn θ.tree β γ univ) (τ : ℝ) (s : Classes) :
    HasDerivAt (fun t => θ.weighted (θ.project (γ t)) s)
      (rewardMass θ.tree β (γ τ).1 s - θ.weighted (θ.project (γ τ)) s) τ := by
  have hd := θ.project_deriv hγ τ
  have hq : HasDerivAt (Prod.fst ∘ θ.project ∘ γ)
      ((shares β (γ τ).1).1 - (θ.project (γ τ)).1) τ := hasFDerivAt_fst.comp_hasDerivAt τ hd
  have hr : HasDerivAt (Prod.snd ∘ θ.project ∘ γ)
      ((shares β (γ τ).1).2 - (θ.project (γ τ)).2) τ := hasFDerivAt_snd.comp_hasDerivAt τ hd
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

theorem discrepancy_deriv (hγ : IsJointTrajectoryOn θ.tree β γ univ) (τ : ℝ) (s : Classes) :
    HasDerivAt (θ.discrepancy s ∘ γ) (0 - θ.discrepancy s (γ τ)) τ := by
  have hd := (hγ.hasDerivWithinAt_frequency_mul_value (mem_univ τ) s).hasDerivAt univ_mem
  rw [mul_comm (propensity _ _ _ _), assessment_mul_propensity] at hd
  convert hd.sub (θ.weighted_deriv hγ τ s) using 1 <;> try rfl
  unfold discrepancy
  ring

theorem weighted_project (h : HasCompactJointOrbits θ.tree β K) (hp : p ∈ K) (s : Classes) :
    p.2 s * p.1 s = θ.weighted (θ.project p) s := by
  obtain ⟨⟨_, _, h₁⟩, _, _, h₂⟩ := h.bounds (g := fun _ => 0) (θ.continuous_discrepancy s)
    (fun _ hγ => θ.discrepancy_deriv hγ 0 s) hp
  exact sub_eq_zero.mp (le_antisymm h₂ h₁)

theorem values_project (h : HasCompactJointOrbits θ.tree β K) (hp : p ∈ K) :
    θ.values (θ.project p) = p.1 := by
  rw [θ.values_eq (θ.project_mem h hp), θ.freq_project (h.domain hp)]
  funext s
  rw [← θ.weighted_project h hp, mul_div_cancel_left₀ _ ((h.domain hp).2.1 s).ne']

theorem field_deriv (h : HasCompactJointOrbits θ.tree β K)
    (hγ : IsJointTrajectoryOn θ.tree β γ univ) (hK : ∀ τ, γ τ ∈ K) (τ : ℝ) :
    HasDerivAt (θ.project ∘ γ) (θ.field β (θ.project (γ τ))) τ := by
  rw [field, θ.values_project h (hK τ)]
  exact θ.project_deriv hγ τ

theorem project_injOn (h : HasCompactJointOrbits θ.tree β K) : InjOn θ.project K := by
  intro x hx y hy he
  exact Prod.ext (by rw [← θ.values_project h hx, he, θ.values_project h hy])
    (by rw [← θ.freq_project (h.domain hx), he, θ.freq_project (h.domain hy)])

end Θ

end Cycling.Robust

end CQL
