module

public import CQL.Bayesian.LawBalls
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Full support of the induced prior

The ambient image of the closed product of simplices is compact.
The image of every simplex point, including a boundary point, lies
in the support of the induced prior.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Thickness
open MeasureTheory Set Metric Filter
open scoped Topology
variable {S Y : Type*} [Fintype S] [Fintype Y]

omit [Fintype S] in
theorem compact_weights : IsCompact (range (weights (S := S) (Y := Y))) := by
  let C := {x : S → Y → ℝ | ∀ i, ∑ j, x i j = 1}
  have hc : IsClosed C := by
    simp only [C,ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq
      (continuous_finsetSum _ fun j _ => (continuous_apply j).comp (continuous_apply i))
      continuous_const
  have he : range (weights (S := S) (Y := Y)) = Icc 0 1 ∩ C := by
    ext x
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨⟨fun i j => (q i).nonneg j, fun i j => (q i).le_one j⟩,fun i => (q i).total⟩
    · rintro ⟨⟨hn,_⟩,hs⟩
      exact ⟨fun i => ⟨x i,hn i,hs i⟩,rfl⟩
  rw [he]
  exact isCompact_Icc.inter_right hc

variable {B : Type*} [MetricSpace B] [MeasurableSpace B] [BorelSpace B]
    [DecidableEq Y] {a : S → Y → ℝ} {P : Measure (S → Y → ℝ)}
    {f : (S → Y → ℝ) → B}

theorem prior_support (ha : PositiveShapes a) (hp : ProductPrior a P)
    (hf : LipschitzWith 1 f) :
    (P.map f).support = f '' range weights := by
  have := hp.probability ha
  apply Subset.antisymm
  · have hc := (compact_weights.image hf.continuous).isClosed
    apply Measure.support_subset_of_isClosed hc
    apply (ae_map_iff hf.continuous.measurable.aemeasurable hc.measurableSet).mpr
    filter_upwards [hp.interior ha] with x hx
    refine ⟨x,⟨fun i => ⟨x i,?_,(hx i).2⟩,rfl⟩,rfl⟩
    intro j
    have hu := (hx i).1 j
    simp only [Finset.mem_univ,ite_true] at hu
    exact hu.le
  · obtain ⟨C,hC,hh⟩ := inherited ha hp hf
    rintro _ ⟨_,⟨q,rfl⟩,rfl⟩
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hU
    have hr' := lt_min hr one_pos
    have hpos := (mul_pos hC (Real.rpow_pos_of_pos hr' (exponent a))).trans_le
      (hh q _ hr' (min_le_right _ _))
    exact lt_of_lt_of_le (ENNReal.toReal_pos_iff.mp hpos).1
      (measure_mono ((ball_subset_ball (min_le_left r 1)).trans hb))

end CQL.Bayesian.Thickness
