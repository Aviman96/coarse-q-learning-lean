module

public import CQL.OrbitWelfare.Histories
public import CQL.Probability.MenuCalendar
public import CQL.StochasticCycle.Robust
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The plane as observed frequencies

The coordinates X,Y use all dates as denominator. The two observed
frequencies differ from the image of the joint state by a term tending
to zero, even when the value process has no limit.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace CQL.Cycling.Robust.Record
open Probability

universe a i w

def actual (θ : Θ) (p : ℝ × ℝ) : ℝ × ℝ := (θ.X p.1,θ.Y p.2)

theorem coordinates (θ : Θ) (z : Joint) :
    actual θ (θ.project z) = (θ.a - z.2 0, θ.b + θ.c - z.2 2) := by
  have ha := θ.a_pos
  have hb := θ.b_pos
  ext <;> simp only [actual,Θ.X,Θ.Y,Θ.project] <;> field_simp
  ring

variable {A : Type a} {I : Type i} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [MeasurableSpace A] [MeasurableSpace I] {Ω : Type w} [MeasurableSpace Ω]
  {D : ObjectiveModel A I} {e : D.ActiveClass ≃ Classes} {R : RewardLaws A}
  {X : Draws Ω A I} {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : Prior I} {v₀ : Valuation I} {θ : Θ} {β : Sensitivity}

theorem menu_rates (rel : TableRelabel D.reducedTree θ.tree e)
    (hs : ObjectiveSampling D R X P β κ v₀) (m : Finset Classes) :
    ∀ᵐ x ∂P, Tendsto (rate D e X x m) atTop (𝓝 (mass0 θ.tree m)) := by
  rw [← seen_mass rel m]
  exact hs.menu_average (seen D e m)

theorem tracking (rel : TableRelabel D.reducedTree θ.tree e)
    (hs : ObjectiveSampling D R X P β κ v₀) :
    ∀ᵐ x ∂P, let z := TableRelabel.state e ∘ jointObservationState D X κ v₀ x
      Tendsto (fun n => pair D e X x n - actual θ (θ.project (z n))) atTop (𝓝 0) := by
  filter_upwards [hs.positiveMenus, hs.activeChoices, hs.supportedArm, menu_rates rel hs ab,
    menu_rates rel hs bc, menu_rates rel hs onlyC] with x hp hx ha h₁ h₂ h₃
  have h₁' : Tendsto (rate D e X x ab) atTop (𝓝 θ.a) := by
    rw [mass0_of_mem θ.tree (show ab ∈ support.menus by decide)] at h₁
    exact h₁
  have h₂' : Tendsto (rate D e X x bc) atTop (𝓝 θ.b) := by
    rw [mass0_of_mem θ.tree (show bc ∈ support.menus by decide)] at h₂
    exact h₂
  have h₃' : Tendsto (rate D e X x onlyC) atTop (𝓝 θ.c) := by
    rw [mass0_of_mem θ.tree (show onlyC ∈ support.menus by decide)] at h₃
    exact h₃
  have hu := (h₁'.sub_const θ.a).sub (prior_error D X x κ (e.symm 0) hx)
  have hv := ((h₂'.add h₃').sub_const (θ.b + θ.c)).sub (prior_error D X x κ (e.symm 2) hx)
  rw [sub_self,sub_zero] at hu hv
  have he := frequencies rel hp hx ha
  dsimp only
  refine (hu.prodMk_nhds hv).congr' (.of_forall fun n => ?_)
  dsimp only
  rw [coordinates]
  apply Prod.ext
  · simp only [Prod.fst_sub, pair, (he n).1, Function.comp_apply,
      TableRelabel.state, jointObservationState]
    ring
  · simp only [Prod.snd_sub, pair, (he n).2, Function.comp_apply,
      TableRelabel.state, jointObservationState]
    ring

theorem same_limits {x y : ℕ → ℝ × ℝ}
    (h : Tendsto (fun n => x n - y n) atTop (𝓝 0)) :
    subsequentialLimits x = subsequentialLimits y := by
  apply Subset.antisymm
  · rintro p ⟨j,hj,hp⟩
    refine ⟨j,hj,?_⟩
    simpa only [Function.comp_def,sub_sub_cancel,sub_zero] using hp.sub (h.comp hj.tendsto_atTop)
  · rintro p ⟨j,hj,hp⟩
    refine ⟨j,hj,?_⟩
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using (h.comp hj.tendsto_atTop).add hp

end CQL.Cycling.Robust.Record
