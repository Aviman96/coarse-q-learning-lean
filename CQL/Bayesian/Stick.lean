module

public import CQL.Bayesian.BetaUpdate
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.FieldSimp

/-!
# Updating the first and later coordinates of a random stick

A beta fraction t is assigned to i and the remaining mass is spread
according to an independent law. Size bias at a later coordinate
therefore tilts both the remaining mass and its relative composition.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian
open ProbabilityTheory MeasureTheory
open scoped ENNReal

variable {Y : Type*} [DecidableEq Y]

def stick (i : Y) (p : ℝ × (Y → ℝ)) (y : Y) : ℝ :=
  if y = i then p.1 else (1-p.1) * p.2 y

theorem measurable_stick (i : Y) : Measurable (stick i) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j = i
  · simpa only [stick, ite_eq_left h] using
      (measurable_fst : Measurable (Prod.fst : ℝ × (Y → ℝ) → ℝ))
  · simpa only [stick, Pi.mul_def, Pi.sub_def, ite_eq_right h] using
      ((measurable_const.sub measurable_fst).mul
        ((measurable_pi_apply j).comp measurable_snd) :
          Measurable (fun p : ℝ × (Y → ℝ) => (1-p.1) * p.2 j))

def stickLaw (i : Y) (a b : ℝ) (μ : Measure (Y → ℝ)) :=
  ((betaMeasure a b).prod μ).map (stick i)

def Tilt (i : Y) (c : ℝ) (μ ν : Measure (Y → ℝ)) : Prop :=
  ∀ f : (Y → ℝ) → ℝ≥0∞, Measurable f →
    ∫⁻ x, ENNReal.ofReal (x i) * f x ∂μ = ENNReal.ofReal c * ∫⁻ x, f x ∂ν

variable {μ ν : Measure (Y → ℝ)} {a b c : ℝ} {i j : Y}

theorem stick_integral [SFinite μ] (a b : ℝ) (i : Y) {f : (Y → ℝ) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂stickLaw i a b μ =
      ∫⁻ t, ∫⁻ x, f (stick i (t,x)) ∂μ ∂betaMeasure a b := by
  rw [stickLaw,lintegral_map hf (measurable_stick i)]
  exact lintegral_prod _ (hf.comp (measurable_stick i)).aemeasurable

theorem stick_first [SFinite μ] (ha : 0 < a) (hb : 0 < b) (i : Y) :
    Tilt i (a/(a+b)) (stickLaw i a b μ) (stickLaw i (a+1) b μ) := by
  intro f hf
  have hw : Measurable (fun x => ENNReal.ofReal (x i) * f x) :=
    (measurable_pi_apply i).ennreal_ofReal.mul hf
  have hg : Measurable (fun t => ∫⁻ x, f (stick i (t,x)) ∂μ) :=
    (hf.comp (measurable_stick i)).lintegral_prod_right'
  rw [stick_integral _ _ _ hw,stick_integral _ _ _ hf,← beta_head ha hb hg]
  apply lintegral_congr
  intro t
  simp only [show ∀ x : Y → ℝ, stick i (t,x) i = t from fun _ => ite_eq_left rfl]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem stick_later [SFinite μ] [SFinite ν] (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hj : j ≠ i) (h : Tilt j c μ ν) :
    Tilt j (c * (b/(a+b))) (stickLaw i a b μ) (stickLaw i a (b+1) ν) := by
  intro f hf
  have hw : Measurable (fun x => ENNReal.ofReal (x j) * f x) :=
    (measurable_pi_apply j).ennreal_ofReal.mul hf
  have hg : Measurable (fun t => ∫⁻ x, f (stick i (t,x)) ∂ν) :=
    (hf.comp (measurable_stick i)).lintegral_prod_right'
  rw [stick_integral _ _ _ hw,stick_integral _ _ _ hf,ENNReal.ofReal_mul hc,
    mul_assoc,← beta_tail ha hb hg,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [beta_interior a b] with t ht
  have ht' : Measurable (fun x => f (stick i (t,x))) :=
    (hf.comp (measurable_stick i)).comp measurable_prodMk_left
  simp only [show ∀ x : Y → ℝ, stick i (t,x) j = (1-t) * x j from fun _ => ite_eq_right hj,
    ENNReal.ofReal_mul (sub_nonneg.mpr ht.2.le),mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,h _ ht',mul_left_comm]

end CQL.Bayesian
