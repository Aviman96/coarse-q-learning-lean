module

public import CQL.Bayesian.ProductVolume
public import CQL.Bayesian.SignalLaw
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The induced laws inherit the parameter-ball bound

The ambient maps restrict to the exact subjective laws on simplex
points. Their Lipschitz constants are at most one, also with the
enlarged signal and plan spaces.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Thickness
open MeasureTheory Set Metric
variable {S Y : Type*} [Fintype S] [Fintype Y]

def weights (q : S → Law Y) (i : S) := (q i).mass

theorem near_ball (q : S → Law Y) {r : ℝ} (hr : 0 < r) :
    near q r = ball (weights q) r := by
  ext x
  simp only [near,mem_ofPred_eq,mem_ball,dist_pi_lt_iff hr,weights,Real.dist_eq]

theorem inherited {B : Type*} [MetricSpace B] [MeasurableSpace B] [BorelSpace B]
    [DecidableEq Y] {a : S → Y → ℝ} {P : Measure (S → Y → ℝ)}
    (ha : PositiveShapes a) (hp : ProductPrior a P)
    {f : (S → Y → ℝ) → B} (hf : LipschitzWith 1 f) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : S → Law Y, ∀ r : ℝ, 0 < r → r ≤ 1 →
      C * r ^ exponent a ≤ (P.map f).real (ball (f (weights q)) r) := by
  have := hp.probability ha
  obtain ⟨C,hC,hh⟩ := product_thickness ha hp
  refine ⟨C,hC,fun q r hr hr' => (hh q r hr hr').trans ?_⟩
  rw [near_ball _ hr,measureReal_def,measureReal_def,Measure.map_apply
    hf.continuous.measurable measurableSet_ball]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro x hx
  exact (hf.dist_le_mul x (weights q)).trans_lt (by simpa using (mem_ball.mp hx))

variable [DecidableEq S] {T : ReducedTree S} (D : Model T Y)

def lawMap (x : S → Y → ℝ) (φ : Selector T.support) (p : Menu T.support × Y) :=
  D.subjective.val p.1 * x (φ p.1).val p.2

def signalMap (α : Law (Selector T.support)) (x : S → Y → ℝ)
    (F : Model.Contingent α) (p : α.Live × Menu T.support × Y) :=
  α.mass p.1.val * lawMap D x (F p.1) p.2

theorem lawMap_eq (q : S → Law Y) (φ : Selector T.support) :
    lawMap D (weights q) φ = (D.subjectiveLaw q φ).mass := rfl

theorem signalMap_eq (α : Law (Selector T.support)) (q : S → Law Y) (F : Model.Contingent α) :
    signalMap D α (weights q) F = (D.proposedLaw α F q).mass := rfl

theorem dist_scale {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (x y : ℝ) :
    dist (a*x) (a*y) ≤ dist x y := by
  rw [Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos ha]
  exact mul_le_of_le_one_left (abs_nonneg _) ha'

theorem lawMap_lipschitz : LipschitzWith 1 (lawMap D) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul]
  refine (dist_pi_le_iff dist_nonneg).mpr fun φ =>
    (dist_pi_le_iff dist_nonneg).mpr fun p => ?_
  have h : D.subjective.val p.1 ≤ 1 := (Finset.single_le_sum (f := D.subjective.val)
    (fun j _ => (D.subjective.property.1 j).le) (Finset.mem_univ _)).trans_eq D.subjective.property.2
  exact (dist_scale (D.subjective.property.1 _) h _ _).trans
    ((dist_le_pi_dist _ _ p.2).trans (dist_le_pi_dist x y (φ p.1).val))

theorem signalMap_lipschitz (α : Law (Selector T.support)) :
    LipschitzWith 1 (signalMap D α) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul]
  refine (dist_pi_le_iff dist_nonneg).mpr fun F =>
    (dist_pi_le_iff dist_nonneg).mpr fun p => ?_
  have h : dist (lawMap D x) (lawMap D y) ≤ dist x y := by
    simpa using (lawMap_lipschitz D).dist_le_mul x y
  exact (dist_scale p.1.property (α.le_one _) _ _).trans
    ((dist_le_pi_dist _ _ p.2).trans ((dist_le_pi_dist _ _ (F p.1)).trans h))

end CQL.Bayesian.Thickness
