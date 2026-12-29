module

public import CQL.ProjectedCycles.Incidences
public import CQL.Probability.EscapeExcitationTransport
public import CQL.Probability.CenteredNonconvergence

/-!
# The three menu frequencies and five positive incidence frequencies

The observed menu is the class image of the physical menu. Several
physical implementations can therefore contribute to the same event.
-/

@[expose] public section
noncomputable section
namespace CQL.Probability
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
  {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
  [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}
  {w : Finset S} {s : S}

theorem ObjectiveSampling.menu_frequencies (h : ObjectiveSampling D R X P β κ v₀) :
    ∀ᵐ x ∂P, ∀ w : Finset S, Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range n, if (observed D X k x).1 = w then (1:ℝ) else 0) / (n:ℝ))
      atTop (𝓝 (rawMenuMass D w)) := by
  rw [ae_all_iff]
  intro w
  have hh := h.menu_average (fun ψ => if ψ.val.image D.classOf = w then 1 else 0)
  simp only [rawMenuMass,Finset.sum_filter,mul_ite,mul_one,mul_zero] at hh ⊢
  exact hh

open Cycling Cycling.Robust
variable {e : D.ActiveClass ≃ Classes}

theorem ObjectiveSampling.centered_incidence (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) (rel : TableRelabel D.reducedTree baseTree e) :
    ∀ᵐ x ∂P, ∀ w ∈ Cycling.support.menus,
      Tendsto (fun n : ℕ =>
        (∑ k ∈ Finset.range n, if (observed D X k x).1 = escapeMenu D e w then (1:ℝ) else 0)
          / (n:ℝ)) atTop (𝓝 (1/3)) ∧
      ∀ i ∈ w, 0 < liminf (fun n : ℕ =>
        (∑ k ∈ Finset.range n, occurrence D X (escapeMenu D e w) (e.symm i).val k x) /
          (n:ℝ)) atTop := by
  filter_upwards [h.menu_frequencies,h.positive_occurrences hm] with x hx hy
  intro w hw
  have he : rawMenuMass D (escapeMenu D e w) = 1/3 := by
    rw [escapeMenu_mass (θ := centeredTable) rel,mass0_of_mem centeredTable.tree hw]
    rfl
  exact ⟨he ▸ hx (escapeMenu D e w),fun i hi =>
    hy _ (he.symm ▸ (by norm_num : (0:ℝ) < 1/3)) _ (mem_escapeMenu hi)⟩

end CQL.Probability
