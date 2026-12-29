module

public import CQL.InfiniteMenus.Mixture
public import CQL.MenuRewards.Transition

/-!
# One observed period

Integrate the physical experiment over each cell without normalizing it.
A finite menu-dependent model with one representative per class has the
same observed transitions for all valuations and sensitivities.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CQL.InfiniteMenus.Data
open Probability

variable {Z A S : Type*} [MeasurableSpace Z] [MeasurableSpace A] [DecidableEq S]
  (D : Data Z A S)

theorem representatives_id (p : PhysicalMenu S) {s : S} (hs : s ∈ p.val) :
    representatives id p s = {s} := by
  ext a
  simp [representatives]
  exact fun h => h ▸ hs

def tag (p : PhysicalMenu S) (s : S) (r : ℝ) : Observation S := (p.val,s,r)

variable [Fintype S] [MeasurableSpace S]

omit [Fintype S] in
theorem measurable_tag (p : PhysicalMenu S) (s : S) : Measurable (tag p s) := by
  unfold tag
  fun_prop

def experiment (β : Sensitivity) (v : Valuation S) : Measure (Observation S) :=
  ∑ p : PhysicalMenu S, ∑ s : S, ENNReal.ofReal (logit β v p.val s) •
    (D.row s ∘ₘ D.state.restrict (D.cell p)).map (tag p s)

def piece (p : PhysicalMenu S) (s : S) (B : Set (Observation S)) : Z → ℝ≥0∞ :=
  (D.cell p).indicator fun z => D.row s z (tag p s ⁻¹' B)

theorem measurable_piece (p : PhysicalMenu S) (s : S) {B : Set (Observation S)}
    (hB : MeasurableSet B) : Measurable (D.piece p s B) :=
  ((D.row s).measurable_coe (measurable_tag p s hB)).indicator (D.measurable_cell p)

theorem experiment_apply (β : Sensitivity) (v : Valuation S)
    {B : Set (Observation S)} (hB : MeasurableSet B) :
    D.experiment β v B = ∑ p : PhysicalMenu S, ∑ s : S,
      ENNReal.ofReal (logit β v p.val s) * ∫⁻ z, D.piece p s B z ∂D.state := by
  simp only [experiment,sum_apply,smul_apply,smul_eq_mul,Measure.map_apply (measurable_tag _ _) hB,
    Measure.bind_apply (measurable_tag _ _ hB) (D.row _).aemeasurable,
    piece,lintegral_indicator (D.measurable_cell _)]

omit [MeasurableSpace S] in
theorem split_cell (β : Sensitivity) (v : Valuation S) (B : Set (Observation S)) (z : Z) :
    (∑ s : S, ENNReal.ofReal (logit β v (D.menu z).val s) *
      D.row s z (tag (D.menu z) s ⁻¹' B)) =
    ∑ p : PhysicalMenu S, ∑ s : S, ENNReal.ofReal (logit β v p.val s) * D.piece p s B z := by
  rw [Finset.sum_eq_single (D.menu z)]
  · simp [piece,cell]
  · intro p _ hp
    simp [piece,cell,hp.symm]
  · simp

/-- This is the original experiment. In particular the implementation
and the selected reward draw are integrated before the state is forgotten. -/
theorem physical_apply (β : Sensitivity) (v : Valuation S)
    {B : Set (Observation S)} (hB : MeasurableSet B) :
    D.experiment β v B = ∫⁻ z, ∑ s : S, ENNReal.ofReal (logit β v (D.menu z).val s) *
      ∫⁻ a, D.reward a (tag (D.menu z) s ⁻¹' B) ∂D.implement s z ∂D.state := by
  have hm (p : PhysicalMenu S) (s : S) :
      Measurable fun z => ENNReal.ofReal (logit β v p.val s) * D.piece p s B z :=
    measurable_const.mul (D.measurable_piece p s hB)
  have he (z : Z) := D.split_cell β v B z
  simp only [row,Kernel.comp_apply' _ _ _ (measurable_tag _ _ hB)] at he
  rw [D.experiment_apply _ _ hB]
  simp_rw [he]
  rw [lintegral_finsetSum _ (fun p _ => Finset.measurable_fun_sum _ fun s _ => hm p s)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [lintegral_finsetSum _ (fun s _ => hm p s)]
  exact Finset.sum_congr rfl fun s _ =>
    (lintegral_const_mul _ (D.measurable_piece p s hB)).symm

theorem experiment_eq (β : Sensitivity) (v : Valuation S) :
    D.experiment β v = D.finite.experiment β v := by
  ext B hB
  rw [D.finite.experiment_apply _ _ hB]
  simp only [experiment,sum_apply,smul_apply,smul_eq_mul,Measure.map_apply (measurable_tag _ _) hB,
    D.mass_mix,finite,Finset.image_id]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ p.val
  · rw [representatives_id p hs]
    rcases (D.mass_nonneg p).eq_or_lt with hz | hp
    · simp [← hz]
    · simp [law,hp,hs,ENNReal.ofReal_mul (D.mass_nonneg p),mul_left_comm,mul_assoc]
      rfl
  · simp [logit_of_notMem β v hs]

theorem reduction (β : Sensitivity) (v : Valuation S) :
    D.experiment β v = reducedStep D.finite.model D.finite.rewards β v :=
  (D.experiment_eq β v).trans (D.finite.experiment_eq β v)

theorem measurable_experiment (β : Sensitivity) : Measurable (D.experiment β) := by
  rw [show D.experiment β = D.finite.experiment β from funext (D.experiment_eq β)]
  exact D.finite.measurable_experiment β

theorem experiment_probability (β : Sensitivity) (v : Valuation S) :
    IsProbabilityMeasure (D.experiment β v) := by
  rw [D.reduction,← map_physicalStep_observe]
  let := physicalStep_probability D.finite.model D.finite.rewards β v
  constructor
  rw [Measure.map_apply (measurable_observe _) MeasurableSet.univ,preimage_univ,measure_univ]

end CQL.InfiniteMenus.Data
