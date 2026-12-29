module

public import CQL.Bayesian.Dirichlet
public import CQL.Bayesian.FiniteLaws
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Ring

/-!
# Support of a Dirichlet stick construction

The construction gives actual probability vectors, including with
a one-element alphabet. Every coordinate in the current alphabet
is strictly positive almost surely.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian
open ProbabilityTheory MeasureTheory Filter Set
open scoped ENNReal

variable {Y : Type*} [DecidableEq Y]

def InteriorOn (s : Finset Y) (x : Y → ℝ) : Prop :=
  (∀ j, if j ∈ s then 0 < x j else x j = 0) ∧ massOn x s = 1

variable {a : Y → ℝ} {s : Finset Y} {μ : Measure (Y → ℝ)} {x : Y → ℝ}

theorem InteriorOn.insert {i : Y} (hi : i ∉ s) {t : ℝ} (ht : 0 < t ∧ t < 1)
    (hx : InteriorOn s x) : InteriorOn (insert i s) (stick i (t,x)) := by
  constructor
  · intro j
    by_cases hj : j = i
    · simpa [hj,stick] using ht.1
    have hh := hx.1 j
    by_cases hs : j ∈ s
    · rw [ite_eq_left hs] at hh
      simpa [stick,hj,hs] using mul_pos (sub_pos.mpr ht.2) hh
    · rw [ite_eq_right hs] at hh
      simp [stick,hj,hs,hh]
  · have he : massOn (stick i (t,x)) s = (1-t) * massOn x s := by
      unfold massOn
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      exact ite_eq_right (show j ≠ i from fun e => hi (e ▸ hj))
    rw [mass_insert _ hi,he,hx.2]
    simp [stick]

variable [Fintype Y]

theorem measurable_interior (s : Finset Y) : MeasurableSet {x | InteriorOn s x} := by
  unfold InteriorOn
  rw [ofPred_and,ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun j => ?_) ?_
  · by_cases hj : j ∈ s
    · simp only [ite_eq_left hj]
      exact measurableSet_lt measurable_const (measurable_pi_apply j)
    · simp only [ite_eq_right hj]
      exact measurableSet_eq_fun (measurable_pi_apply j) measurable_const
  · have h : Measurable (fun x : Y → ℝ => massOn x s) :=
      Finset.measurable_fun_sum _ fun j _ => measurable_pi_apply j
    exact measurableSet_eq_fun h measurable_const

theorem Dirichlet.interior (h : Dirichlet a s μ) (ha : ∀ i, 0 < a i) :
    ∀ᵐ x ∂μ, InteriorOn s x := by
  induction h with
  | point i =>
    apply (ae_dirac_iff (measurable_interior _)).mpr
    constructor
    · intro j
      by_cases hj : j = i <;> simp [hj]
    · simp [massOn]
  | @insert s μ i hi hs h ih =>
    let _ := h.probability ha
    let _ := isProbabilityMeasureBeta (ha i) (mass_pos ha hs)
    unfold stickLaw
    apply (ae_map_iff (measurable_stick i).aemeasurable (measurable_interior _)).mpr
    have hh := (measurable_stick i) (measurable_interior (Insert.insert i s))
    apply (Measure.ae_prod_iff_ae_ae hh).mpr
    filter_upwards [beta_interior (a i) (massOn a s)] with t ht
    filter_upwards [ih] with y hy
    exact hy.insert hi ht

theorem InteriorOn.positive (h : InteriorOn Finset.univ x) (j : Y) : 0 < x j := by
  simpa using h.1 j

theorem InteriorOn.le_one (h : InteriorOn Finset.univ x) (j : Y) : x j ≤ 1 :=
  (Finset.single_le_sum (f := x) (fun k _ => (h.positive k).le)
    (Finset.mem_univ j)).trans_eq h.2

def InteriorOn.law (h : InteriorOn Finset.univ x) : Law Y :=
  ⟨x, fun j => (h.positive j).le, h.2⟩

end CQL.Bayesian
