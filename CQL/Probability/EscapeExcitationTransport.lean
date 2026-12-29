module

public import CQL.Probability.EscapePath
public import CQL.Examples.RobustEscapeInnovation
import Mathlib.Tactic.Ring

/-!
# An observed incidence in the three relabeled sufficient coordinates

All original physical menus giving the same pair of active class labels
are pooled. This preserves the actual menu probabilities, conditional
means and choice probabilities.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace CQL.Cycling.Robust
open Probability

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  {D : ObjectiveModel A S} {X : Draws Ω A S} {θ : Θ}
  {e : D.ActiveClass ≃ Classes}

/-- The original reduced menu underlying a relabeled row. -/
def escapeMenu (D : ObjectiveModel A S) (e : D.ActiveClass ≃ Classes) (w : Finset Classes) :
    Finset S := D.originalMenu (w.image e.symm)

theorem mem_escapeMenu {w : Finset Classes} {i : Classes} (hi : i ∈ w) :
    (e.symm i).val ∈ escapeMenu D e w :=
  Finset.mem_map.mpr ⟨_, Finset.mem_image_of_mem e.symm hi, rfl⟩

theorem escapeMenu_mass (h : TableRelabel D.reducedTree θ.tree e) (w : Finset Classes) :
    rawMenuMass D (escapeMenu D e w) = mass0 θ.tree w := by
  rw [rawMenuMass, escapeMenu, ← D.reduced_mass0_original, h.1]
  simp [Finset.image_image]

theorem escapeMenu_mean (h : TableRelabel D.reducedTree θ.tree e)
    {w : Finset Classes} (hw : w ∈ support.menus) {i : Classes} (hi : i ∈ w) :
    rawMean D (escapeMenu D e w) (e.symm i).val = payoff0 θ.tree w i := by
  have hw' : w.image e.symm ∈ D.reducedTree.support.menus := by
    rw [← mass0_pos_iff D.reducedTree, h.1]
    simpa [Finset.image_image] using (show w ∈ θ.tree.support.menus from hw)
  let m : Menu D.reducedTree.support := ⟨_, hw'⟩
  have hi' : e.symm i ∈ m.val := Finset.mem_image_of_mem _ hi
  refine (rawMean_eq_reducedPayoff D ⟨m, e.symm i, hi'⟩).trans ?_
  refine (payoff0_of_mem D.reducedTree m.property hi').symm.trans ((h.2 m _ hi').trans ?_)
  simp [m, Finset.image_image]

theorem escapeMenu_logit (β : Sensitivity) (V : Valuation S) {w : Finset Classes}
    {i : Classes} (hi : i ∈ w) :
    logit β V (escapeMenu D e w) (e.symm i).val =
      logit β (D.restrictValuation V ∘ e.symm) w i := by
  rw [logit_of_mem _ _ (mem_escapeMenu hi), logit_of_mem _ _ hi]
  simp only [logitDenom, escapeMenu, ObjectiveModel.originalMenu, Finset.sum_map,
    Finset.sum_image e.symm.injective.injOn, Function.comp_apply,
    Function.Embedding.coe_subtype, ObjectiveModel.restrictValuation]

theorem escapeDraw_of_choice (k : ℕ) {x : Ω} {i : Classes}
    (hi : X.choice k x = (e.symm i).val) :
    escapeDraw D e X k x = escapeOutcome i (reward X k x) := by
  apply Prod.ext <;> funext j <;> by_cases he : i = j <;>
    simp [escapeDraw, escapeOutcome, indicatedReward, choiceIndicator, visitIndicator,
      hi, he, Ne.symm, mul_comm]

theorem escape_first_affine (L : State →L[ℝ] (ℝ × ℝ)) (z : State) (i : Classes) (r : ℝ) :
    (L (escapeOutcome i r - z)).1 = (L (escapeOutcome i 0)).1 +
      (L (0, Pi.single i 1)).1 * r - (L z).1 := by
  have he := escapeOutcome_sub i r 0
  rw [sub_zero] at he
  rw [map_sub, sub_eq_iff_eq_add.mp he, map_add, map_smul]
  simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  ring

theorem escapeState_values (κ : Prior S) (v₀ : Valuation S) (k : ℕ) {x : Ω}
    (hx : ∀ j, X.choice j x ∈ D.activeLabels) :
    let z := escapeState D e X κ v₀ k x
    z.2/z.1 = D.restrictValuation (pathValue X κ v₀ k x) ∘ e.symm := by
  have hf := retainedFrequency_mem_simplex (κ := κ) hx k
  intro z
  funext i
  exact mul_div_cancel_left₀ (retainedValue D X κ v₀ k x (e.symm i)) (hf.1 (e.symm i)).ne'

end CQL.Cycling.Robust
