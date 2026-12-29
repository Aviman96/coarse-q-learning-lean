module

public import CQL.Examples.BalancedReduction
public import CQL.Examples.BalancedFilter
import Mathlib.Tactic.Positivity

/-!
# Periodic lift of the balanced gap equation

December 24, Appendix I.1, physical pp. 149–150, lines 9497–9508 and
9533–9536. The third coordinate is determined by the scalar equation.
The full periodic solution is unique for each given periodic gap path.
-/

@[expose] public section
noncomputable section
namespace CQL.Examples.BalancedExample

open Set Real

theorem continuous_g3 : Continuous g3 := by
  have ha := continuous_exp.comp (continuous_fst (X := ℝ) (Y := ℝ))
  have hb := continuous_exp.comp (continuous_snd (X := ℝ) (Y := ℝ))
  exact (hb.sub ha).div
    (((continuous_const.mul ha).add (continuous_const.mul hb)).add continuous_const)
    (fun x => by dsimp; positivity)

variable (β : Sensitivity) (hβ : 0 < (β : ℝ))

include hβ in
/-- For a prescribed periodic solution of the planar system there is
one full periodic trajectory. Its physical period is T/β, and uniqueness
also holds among lifts with any other positive period. -/
theorem unique_lift (z : ℝ → ℝ × ℝ)
    (hz : ∀ τ, HasDerivAt z (gapField (z τ) - (1 / (β : ℝ)) • z τ) τ)
    {T : ℝ} (hT : 0 < T) (hp : Function.Periodic z T) :
    ∃ v : ℝ → Valuation (Fin 3), IsNormalizedTrajectoryOn tree β v univ ∧
      project β v = z ∧ Function.Periodic v (T / (β : ℝ)) ∧
      ∀ u : ℝ → Valuation (Fin 3), IsNormalizedTrajectoryOn tree β u univ →
        project β u = z → (∃ P > (0 : ℝ), Function.Periodic u P) → u = v := by
  let F := fun t : ℝ => g3 (z (β*t))
  have cz : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  have cF : Continuous F := continuous_g3.comp (cz.comp (continuous_const.mul continuous_id))
  have ht (t : ℝ) : z (β * (t + T / β)) = z (β*t) := by
    rw [mul_add,mul_div_cancel₀ _ hβ.ne',hp (β*t)]
  have pF : Function.Periodic F (T / β) := fun t => congrArg g3 (ht t)
  obtain ⟨w,pw,dw,hu⟩ := periodic_filter cF (div_pos hT hβ) pF
  refine ⟨reconstruct β z w,normalized_of_gap β hβ z w hz dw,
    project_reconstruct β hβ z w,?_,?_⟩
  · intro t
    rw [reconstruct,reconstruct,ht,pw t]
  · rintro u hs he ⟨P,hP,hp'⟩
    have hd := ((normalized_iff β hβ u).mp hs).2
    rw [he] at hd
    have hw : (fun t => u t 2) = w :=
      hu _ ⟨P,hP,fun t => congrFun (hp' t) 2⟩ hd
    rw [← reconstruct_project β hβ u,he,hw]

include hβ in
/-- The nonconstant gap orbit gives a nonconstant periodic orbit of the
actual normalized CQL field on the entire real line. -/
theorem lift (z : ℝ → ℝ × ℝ)
    (hz : ∀ t, HasDerivAt z (gapField (z t) - (1 / (β : ℝ)) • z t) t)
    (per : ∃ T > (0 : ℝ), Function.Periodic z T) (hn : ∃ t, z t ≠ z 0) :
    ∃ v : ℝ → Valuation (Fin 3), IsNormalizedTrajectoryOn tree β v univ ∧
      (∃ P > (0 : ℝ), Function.Periodic v P) ∧ (∃ t, v t ≠ v 0) ∧ project β v = z := by
  obtain ⟨T,hT,hp⟩ := per
  obtain ⟨v,hv,he,hper,_⟩ := unique_lift β hβ z hz hT hp
  obtain ⟨τ,hτ⟩ := hn
  refine ⟨v,hv,⟨T/β,div_pos hT hβ,hper⟩,⟨τ / β,fun h => hτ ?_⟩,he⟩
  rw [← he,project,project,zero_div,h]

include hβ in
theorem project_periodic {v : ℝ → Valuation (Fin 3)} {P : ℝ} (hp : Function.Periodic v P) :
    Function.Periodic (project β v) (β * P) := by
  intro τ
  rw [project,project,add_div,mul_div_cancel_left₀ _ hβ.ne',hp (τ/β)]

include hβ in
theorem project_nonconstant {v : ℝ → Valuation (Fin 3)}
    (hv : IsNormalizedTrajectoryOn tree β v univ)
    (per : ∃ P > (0 : ℝ), Function.Periodic v P) (hn : ∃ t, v t ≠ v 0) :
    ∃ τ, project β v τ ≠ project β v 0 := by
  by_contra! h
  obtain ⟨P,hP,hp⟩ := per
  obtain ⟨t,ht⟩ := hn
  let a := g3 (project β v 0)
  have hd := ((normalized_iff β hβ v).mp hv).2
  have he (u : ℝ) : HasDerivAt (fun _ : ℝ => a)
      (g3 (project β v (β*u)) - a) u := by
    rw [h (β*u),show g3 (project β v 0) = a from rfl,sub_self]
    exact hasDerivAt_const _ _
  have hx : (fun s => v s 2) = (fun _ : ℝ => a) :=
    filter_unique hd he ⟨P,hP,fun s => congrFun (hp s) 2⟩ ⟨P,hP,fun _ => rfl⟩
  apply ht
  rw [← reconstruct_project β hβ v,hx,reconstruct,reconstruct,h (β*t),h (β*0)]

end CQL.Examples.BalancedExample
