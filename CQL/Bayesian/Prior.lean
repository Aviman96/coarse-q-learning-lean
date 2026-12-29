module

public import CQL.Bayesian.Moments
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Positive product priors approaching arbitrary class laws

A positive offset for each reward is fixed once. Neither the target
nor the objective law has to give every reward positive probability.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian
open MeasureTheory Filter Topology

variable {S Y : Type*} [Fintype Y]

def approximatingShapes (z : S → Law Y) (b : Y → ℝ) (L : ℝ) (i : S) (j : Y) :=
  L * (z i).mass j + b j

theorem approximating_pos (z : S → Law Y) {b : Y → ℝ} (hb : ∀ j, 0 < b j)
    {L : ℝ} (hL : 0 ≤ L) : PositiveShapes (approximatingShapes z b L) :=
  fun i j => add_pos_of_nonneg_of_pos (mul_nonneg hL ((z i).nonneg j)) (hb j)

theorem approximating_mass (z : S → Law Y) (b : Y → ℝ) (L : ℝ) (i : S) :
    shapeMass (approximatingShapes z b L) i = L + massOn b Finset.univ := by
  simp [shapeMass,massOn,approximatingShapes,Finset.sum_add_distrib,← Finset.mul_sum,(z i).total]

def risk (a : S → Y → ℝ) (z : S → Law Y) (i : S) (j : Y) :=
  (predictive a i j - (z i).mass j)^2 +
    predictive a i j * (1 - predictive a i j) / (shapeMass a i + 1)

def totalRisk [Fintype S] (a : S → Y → ℝ) (z : S → Law Y) :=
  ∑ i, ∑ j, risk a z i j

theorem approximating_prediction (z : S → Law Y) (b : Y → ℝ) (i : S) (j : Y) :
    Tendsto (fun L => predictive (approximatingShapes z b L) i j) atTop (𝓝 ((z i).mass j)) := by
  let m := massOn b Finset.univ
  let x := (z i).mass j
  have ht : Tendsto (fun L : ℝ => L + m) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have h := (tendsto_const_nhds (x := b j - m*x)).div_atTop ht
  apply (show Tendsto (fun L => x + (b j - m*x)/(L+m)) atTop (𝓝 x) by
    simpa using (tendsto_const_nhds (x := x)).add h).congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with L hL
  rw [predictive,approximating_mass]
  change x + (b j - m*x)/(L+m) = (L*x + b j)/(L+m)
  change 0 < L + m at hL
  field_simp
  ring

theorem risk_tendsto (z : S → Law Y) (b : Y → ℝ) (i : S) (j : Y) :
    Tendsto (fun L => risk (approximatingShapes z b L) z i j) atTop (𝓝 0) := by
  have hp := approximating_prediction z b i j
  have hm : Tendsto (fun L : ℝ => shapeMass (approximatingShapes z b L) i + 1) atTop atTop := by
    simp only [approximating_mass]
    exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_id)
  have he := ((hp.sub (tendsto_const_nhds (x := (z i).mass j))).pow 2).add
    ((hp.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hp)).div_atTop hm)
  simpa [risk] using he

theorem totalRisk_tendsto [Fintype S] (z : S → Law Y) (b : Y → ℝ) :
    Tendsto (fun L => totalRisk (approximatingShapes z b L) z) atTop (𝓝 0) := by
  simpa [totalRisk] using tendsto_finsetSum Finset.univ (fun i _ =>
    tendsto_finsetSum Finset.univ (fun j _ => risk_tendsto z b i j))

end CQL.Bayesian
