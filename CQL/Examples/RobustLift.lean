module

public import CQL.Examples.RobustForward
import CQL.Dynamics.FrequencyFilter
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lifting the two-dimensional equation and retaining interior coordinates

December 24, E.2, equations for the general plane and planar field,
lines 5400–5427. The lift works on the full physically admissible plane.
-/

@[expose] public section

noncomputable section

open Set Filter

namespace CQL.Cycling.Robust.Θ

variable (θ : Θ) {β : Sensitivity} {p : ℝ → ℝ × ℝ} {γ : ℝ → Joint}
  {I : Set ℝ} {τ : ℝ}

theorem lift_plane (hd : ∀ t ∈ I, ∀ s, 0 < θ.freq (p t) s)
    (hp : IsIntegralCurveOn p (fun _ => θ.field β) I) :
    IsSufficientTrajectoryOn θ.tree β (θ.plane ∘ p) I := by
  refine ⟨fun t ht => (θ.plane_admissible _).mpr (hd t ht), fun t ht => ?_⟩
  let d := shares β (θ.values (p t))
  have hq : HasDerivWithinAt (fun u => (p u).1) (d.1 - (p t).1) I t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p t)).comp_hasDerivWithinAt t (hp t ht)
  have hr : HasDerivWithinAt (fun u => (p u).2) (d.2 - (p t).2) I t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p t)).comp_hasDerivWithinAt t (hp t ht)
  have ha : θ.weighted (p t) / θ.freq (p t) = θ.values (p t) :=
    (θ.values_eq_of_freq_pos (hd t ht)).symm
  have he : sufficientDrift θ.tree β ((θ.plane ∘ p) t) =
      (θ.freq d - θ.freq (p t), θ.weighted d - θ.weighted (p t)) := by
    change (propensity θ.tree β (θ.weighted (p t) / θ.freq (p t)) - θ.freq (p t),
      rewardMass θ.tree β (θ.weighted (p t) / θ.freq (p t)) - θ.weighted (p t)) = _
    rw [ha, θ.propensity_eq, θ.rewardMass_eq]
  change HasDerivWithinAt (θ.plane ∘ p) (sufficientDrift θ.tree β ((θ.plane ∘ p) t)) I t
  rw [he]
  apply HasDerivWithinAt.prodMk
  · apply hasDerivWithinAt_pi.mpr
    intro s
    fin_cases s
    · convert hq.const_mul θ.a using 1 <;> try rfl
      exact (mul_sub _ _ _).symm
    · convert ((hq.const_sub 1).const_mul θ.a).add
        ((hr.const_sub 1).const_mul θ.b) using 1 <;> try rfl
      dsimp [freq,X,Y]
      ring
    · convert (hr.const_mul θ.b).const_add θ.c using 1 <;> try rfl
      dsimp [freq]
      ring
  · apply hasDerivWithinAt_pi.mpr
    intro s
    fin_cases s
    · convert hq.const_mul (θ.a * θ.u) using 1 <;> try rfl
      exact (mul_sub _ _ _).symm
    · convert (((hq.const_sub 1).const_mul θ.a).const_mul θ.v).add
        (((hr.const_sub 1).const_mul θ.b).const_mul θ.w) using 1 <;> try rfl
      dsimp [weighted,X,Y]
      ring
    · convert (hr.const_mul (θ.b * θ.z)).const_add (θ.c * θ.t) using 1 <;> try rfl
      dsimp [weighted]
      ring

theorem lift_square (hd : MapsTo p I Square)
    (hp : IsIntegralCurveOn p (fun _ => θ.field β) I) :
    IsJointTrajectoryOn θ.tree β (sufficientToJoint ∘ θ.plane ∘ p) I :=
  (θ.lift_plane (fun _ ht => θ.freq_pos (hd ht)) hp).toJoint

private theorem unit_filter {x f : ℝ → ℝ} (ht : 0 ≤ τ) (h0 : 0 < x 0)
    (hd : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt x (f t - x t) (Ici 0) t)
    (hc : ContinuousOn f (Ici 0)) (hf : ∀ t, 0 < f t) : 0 < x τ := by
  have hl := (relaxation_lower_bounds (a := 0) (b := τ) (c := 0) (x := x) (f := f)
    (fun t h => (hd t h.1).mono Icc_subset_Ici_self) (hc.mono Icc_subset_Ici_self)
    (fun t _ => (hf t).le) (right_mem_Icc.mpr ht)).1
  rw [mul_zero,add_zero] at hl
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) h0) hl

private theorem binary_filter {x f : ℝ → ℝ} (ht : 0 ≤ τ) (h0 : x 0 ∈ Ioo (0:ℝ) 1)
    (hd : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt x (f t - x t) (Ici 0) t)
    (hc : ContinuousOn f (Ici 0)) (hf : ∀ t, f t ∈ Ioo (0:ℝ) 1) : x τ ∈ Ioo (0:ℝ) 1 := by
  refine ⟨unit_filter ht h0.1 hd hc (fun t => (hf t).1), sub_pos.mp ?_⟩
  apply unit_filter (x := fun t => 1 - x t) (f := fun t => 1 - f t) ht (sub_pos.mpr h0.2) _
    (continuousOn_const.sub hc) (fun t => sub_pos.mpr (hf t).2)
  intro t ht
  convert (hd t ht).const_sub 1 using 1
  ring

/-- Starting inside the square gives immediate and permanent interiority,
independently of whether the discrepancies have vanished. -/
theorem square_invariant (hγ : IsJointTrajectoryOn θ.tree β γ (Ici 0))
    (h0 : θ.project (γ 0) ∈ Square) (hτ : 0 ≤ τ) : θ.project (γ τ) ∈ Square := by
  have h : Continuous (shares β) := by unfold shares; fun_prop
  have hc := h.comp_continuousOn (continuous_fst.comp_continuousOn hγ.2.continuousOn)
  exact ⟨binary_filter (x := Prod.fst ∘ θ.project ∘ γ)
    (f := fun t => (shares β (γ t).1).1) hτ h0.1
    (fun t ht => (hasFDerivAt_fst (𝕜 := ℝ) (p := θ.project (γ t))).comp_hasDerivWithinAt t
      (θ.project_derivWithin hγ ht))
    hc.fst (fun _ => (shares_mem _ _).1),
    binary_filter (x := Prod.snd ∘ θ.project ∘ γ)
    (f := fun t => (shares β (γ t).1).2) hτ h0.2
    (fun t ht => (hasFDerivAt_snd (𝕜 := ℝ) (p := θ.project (γ t))).comp_hasDerivWithinAt t
      (θ.project_derivWithin hγ ht))
    hc.snd (fun _ => (shares_mem _ _).2)⟩

end CQL.Cycling.Robust.Θ
