module

public import CQL.TransverseEscape.VariationMoments
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic.Linarith

/-!
# Centered truncation of square-integrable innovations

December 24, Appendix A, lines 2606–2616. For a normed space with
the product sup norm, centering can cost a factor four in the second
moment. The discarded part has the same centered form as the retained
part, since the initial innovation is conditionally centered.
-/

@[expose] public section
noncomputable section
namespace CQL.TransverseEscape
open Probability Avoidance ExpandingVariation GenericSelection MeasureTheory Filter Set
open scoped Topology

/-- The innovation indexed by `k` belongs to the step from `k` to `k+1`. -/
def truncationLevel (k : ℕ) : ℝ := Real.sqrt ((k : ℝ) + 1)

theorem truncationLevel_pos (k : ℕ) : 0 < truncationLevel k := by
  unfold truncationLevel
  positivity

theorem truncationLevel_sq (k : ℕ) : truncationLevel k ^ 2 = (k : ℝ) + 1 :=
  Real.sq_sqrt (by positivity)

theorem truncationLevel_tendsto : Tendsto truncationLevel atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right atTop 1
    tendsto_natCast_atTop_atTop)

variable {Ω E : Type*} {m m' : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Ω → E} {b C : ℝ}

/-- Discard norms strictly above `b`, then subtract the conditional
expectation of the remaining vector on the original history. -/
def centeredTruncation (P : Measure Ω) (m : MeasurableSpace Ω)
    (U : Ω → E) (b : ℝ) : Ω → E :=
  let T := {x | ‖U x‖ ≤ b}.indicator U
  T - P[T | m]

namespace Variation

variable [CompleteSpace E] [IsFiniteMeasure P]

theorem center_sq (hm : m ≤ mΩ) (hu : MemLp U 2 P) :
    ∀ᵐ x ∂P, P[fun a => ‖(U - P[U | m]) a‖^2 | m] x ≤
      4 * P[fun a => ‖U a‖^2 | m] x := by
  have he : MemLp P[U | m] 2 P := hu.condExp one_le_two
  have hc := triangle_sq hu he (hu.sub he) (fun _ => norm_sub_le _ _) m
  have hs : P[fun a => ‖P[U | m] a‖^2 | m] = fun a => ‖P[U | m] a‖^2 :=
    condExp_of_stronglyMeasurable hm
      (stronglyMeasurable_condExp.norm.pow 2) he.norm.integrable_sq
  rw [hs] at hc
  filter_upwards [hc,jensen_sq hu m] with x hx hj
  linarith only [hx,hj]

theorem center_norm (hm : m ≤ mΩ) (hu : Integrable U P) :
    ∀ᵐ x ∂P, P[fun a => ‖(U - P[U | m]) a‖ | m] x ≤
      2 * P[fun a => ‖U a‖ | m] x := by
  have hi : Integrable P[U | m] P := integrable_condExp
  have hc := condExp_mono (m := m) (hu.sub hi).norm (hu.norm.add hi.norm)
    (.of_forall fun _ => norm_sub_le _ _)
  have he := condExp_add hu.norm hi.norm m
  rw [condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp.norm hi.norm] at he
  filter_upwards [hc.trans he.le,norm_condExp_le (μ := P) (m := m) U] with x hx hj
  rw [Pi.add_apply] at hx
  linarith only [hx,hj]

theorem complement (hu : MemLp U 2 P) (hc : P[U | m] =ᵐ[P] 0)
    (hs : MeasurableSet {x | ‖U x‖ ≤ b}) :
    let Q := {x | ‖U x‖ ≤ b}ᶜ.indicator U
    U - centeredTruncation P m U b =ᵐ[P] Q - P[Q | m] := by
  let s := {x | ‖U x‖ ≤ b}
  let T := s.indicator U
  change U - (T - P[T | m]) =ᵐ[P] sᶜ.indicator U - P[sᶜ.indicator U | m]
  rw [indicator_compl]
  have hi := hu.integrable one_le_two
  filter_upwards [hc,condExp_sub hi (hi.indicator hs) m] with x hx he
  rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,he,Pi.sub_apply,Pi.sub_apply,hx,Pi.zero_apply,
    zero_sub,sub_neg_eq_add,sub_sub_eq_add_sub]
  exact add_sub_right_comm ..

end Variation

variable [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [IsFiniteMeasure P]

theorem MomentBounds.truncate [SecondCountableTopology E] (h : MomentBounds P m m' U C) (hmm : m ≤ m')
    (hm' : m' ≤ mΩ) (b : ℝ) :
    MomentBounds P m m' (centeredTruncation P m U b) (4*C) := by
  let s := {x | ‖U x‖ ≤ b}
  let T := s.indicator U
  have hs : MeasurableSet[m'] s := h.known (measurableSet_le measurable_norm measurable_const)
  have ht : MemLp T 2 P := h.moment.indicator (hm' _ hs).nullMeasurableSet
  have hi : Integrable T P := ht.integrable one_le_two
  have hm := hmm.trans hm'
  refine ⟨?_,ht.sub (ht.condExp one_le_two),?_,?_⟩
  · exact (h.known.indicator hs).sub (stronglyMeasurable_condExp.mono hmm).measurable
  · have he := condExp_sub hi (integrable_condExp (m := m) (μ := P) (f := T)) m
    rw [condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp,
      sub_self] at he
    exact he
  · have hb := condExp_mono (m := m) ht.norm.integrable_sq h.moment.norm.integrable_sq
      (.of_forall fun x => pow_le_pow_left₀ (norm_nonneg _) (norm_indicator_le_norm_self U x) 2)
    filter_upwards [Variation.center_sq hm ht,hb.trans h.upper] with x hx hy
    exact hx.trans (mul_le_mul_of_nonneg_left hy (by norm_num))

omit [MeasurableSpace E] [BorelSpace E] [IsFiniteMeasure P] in
theorem centeredTruncation_norm (P : Measure Ω) (U : Ω → E)
    (hb : 0 ≤ b) :
    ∀ᵐ x ∂P, ‖centeredTruncation P m U b x‖ ≤ 2*b := by
  let s := {x | ‖U x‖ ≤ b}
  let T := s.indicator U
  have ht : ∀ x, ‖T x‖ ≤ b := by
    intro x
    by_cases h : x ∈ s
    · rw [show T x = U x from indicator_of_mem h _]
      exact h
    · simpa only [T,indicator_of_notMem h,norm_zero] using hb
  have hc := ae_bdd_norm_condExp_of_ae_bdd_norm (m := m) (μ := P) (.of_forall ht)
  filter_upwards [hc] with x hx
  rw [two_mul]
  exact (norm_sub_le (T x) _).trans (add_le_add (ht x) hx)

end CQL.TransverseEscape
