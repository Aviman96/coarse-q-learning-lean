module

public import CQL.CyclingCorner.Range
public import CQL.CyclingCorner.Feedback
public import CQL.CyclingCorner.Physical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Why the robust family uses the positive perturbation

The derivatives below evaluate the two current logit shares. The signs
hold throughout an open family and for every positive sensitivity,
including sensitivities below the common cycling threshold.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust

open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {p q : ℝ × ℝ} {V : Valuation Classes} {u η r : ℝ}
namespace Figure

open Metric
open scoped NNReal


universe a i w

theorem positive_table : table (1/100) = plus := by
  refine Prod.ext rfl ?_
  funext i
  obtain ⟨⟨w,hw⟩,⟨k,hk⟩⟩ := i
  have hh : w = ab ∨ w = bc ∨ w = onlyC := by
    simpa [CQL.Cycling.support] using hw
  rcases hh with hh | hh | hh <;> subst w <;> fin_cases k
  · rfl
  · rfl
  · exact False.elim ((by decide : (2 : Classes) ∉ ab) hk)
  · exact False.elim ((by decide : (0 : Classes) ∉ bc) hk)
  · rfl
  · rfl
  · exact False.elim ((by decide : (0 : Classes) ∉ onlyC) hk)
  · exact False.elim ((by decide : (1 : Classes) ∉ onlyC) hk)
  · change -(3/2:ℝ)/2 = -3/4
    norm_num

structure Feedback (θ : Θ) : Prop where
  directions : ∀ p ∈ Square, θ.Bq p < 0 ∧ 0 < θ.Br p ∧ 0 < θ.Cr p
  changes : ∀ β : Sensitivity, 0 < β → ∀ V : Valuation Classes,
    fderiv ℝ (assessment θ.tree β) V (Pi.single 0 1) 1 < 0 ∧
    fderiv ℝ (assessment θ.tree β) V (Pi.single 1 1) 2 < 0 ∧
    0 < fderiv ℝ (assessment θ.tree β) V (Pi.single 2 1) 1
  failure : ∀ β : Sensitivity, 0 < β →
    (∀ V, 0 < payoffCrowdingCovariance θ.tree β V 1 0 ∧
      0 < payoffCrowdingCovariance θ.tree β V 2 1) ∧ ¬ CovarianceOnBox θ.tree β

theorem feedback (hB : θ.w < θ.v) (hC : θ.t < θ.z) : Feedback θ :=
  ⟨fun _ h => Θ.feedback_signs hB hC h, fun _ h => Θ.cross_signs hB hC h,
    fun _ h => Θ.covariance_failure hB hC h⟩

theorem feedback_table (u : ℝ) : Feedback (table u) := by
  obtain ⟨_,_,_,_,hv,hw,hz,ht⟩ := primitives u
  exact feedback (by norm_num [hw,hv]) (by norm_num [hz,ht])

theorem positive_family :
    ∃ U : Set Θ, IsOpen U ∧ table (1/100) ∈ U ∧ ∃ b : Sensitivity, 0 < b ∧
      ∀ θ ∈ U, Feedback θ ∧ ∀ β ≥ b, RobustCycling.{a,i,w} θ β := by
  obtain ⟨U,ho,hp,b,hb,hf⟩ := uniform_full_cycle
  obtain ⟨W,hw,hw₀,c,_,he⟩ := uniform_cycling.{a,i,w}
  rw [positive_table]
  refine ⟨U ∩ W, ho.inter hw, ⟨hp,hw₀⟩,max b c,hb.trans_le (le_max_left _ _),?_⟩
  intro θ hθ
  obtain ⟨hB,hC,_⟩ := hf θ hθ.1 b le_rfl
  exact ⟨feedback hB hC,fun β hβ => he θ hθ.2 β ((le_max_right b c).trans hβ)⟩

end Figure
end CQL.Cycling.Robust
