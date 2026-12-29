module

public import CQL.CyclingCorner.Figure
public import CQL.Dynamics.CorrectiveAssessment
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Signs of the selected-sample feedback

At fixed positive sensitivity these partial derivatives hold at every
valuation. The B sample improves as r rises, and deteriorates as q
rises. The two displayed cross effects in the manuscript are negative.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust

open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {p q : ℝ × ℝ} {V : Valuation Classes} {u η r : ℝ}

namespace Θ

theorem feedback_signs (hB : θ.w < θ.v) (hC : θ.t < θ.z) (hp : p ∈ Square) :
    θ.Bq p < 0 ∧ 0 < θ.Br p ∧ 0 < θ.Cr p := by
  have hx := θ.X_pos hp.1.2
  have hy := θ.Y_pos hp.2.2
  have hd := sq_pos_of_pos (add_pos hx hy)
  refine ⟨div_neg_of_neg_of_pos (neg_neg_of_pos
    (mul_pos (mul_pos θ.a_pos (sub_pos.mpr hB)) hy)) hd,
    div_pos (mul_pos (mul_pos θ.b_pos (sub_pos.mpr hB)) hx) hd, ?_⟩
  exact div_pos (mul_pos (mul_pos θ.b_pos θ.c_pos) (sub_pos.mpr hC))
    (sq_pos_of_pos (add_pos θ.c_pos (mul_pos θ.b_pos hp.2.1)))

theorem cross_formula (θ : Θ) (β : Sensitivity) (V : Valuation Classes) :
    let p := shares β V
    fderiv ℝ (assessment θ.tree β) V (Pi.single 0 1) 1 =
      θ.Bq p * β * p.1 * (1-p.1) ∧
    fderiv ℝ (assessment θ.tree β) V (Pi.single 1 1) 2 =
      -θ.Cr p * β * p.2 * (1-p.2) ∧
    fderiv ℝ (assessment θ.tree β) V (Pi.single 2 1) 1 =
      θ.Br p * β * p.2 * (1-p.2) := by
  have h := (θ.hasFDerivAt_values (shares_mem β V)).comp V (hasFDerivAt_shares β V)
  rw [show θ.values ∘ shares β = assessment θ.tree β from
    funext fun v => (θ.assessment_eq β v).symm] at h
  rw [h.fderiv]
  refine ⟨?_,?_,?_⟩ <;> simp [shareDerivative,valueDerivative,qProj,rProj] <;> ring

theorem cross_signs (hB : θ.w < θ.v) (hC : θ.t < θ.z) (hb : 0 < β)
    (V : Valuation Classes) :
    fderiv ℝ (assessment θ.tree β) V (Pi.single 0 1) 1 < 0 ∧
    fderiv ℝ (assessment θ.tree β) V (Pi.single 1 1) 2 < 0 ∧
    0 < fderiv ℝ (assessment θ.tree β) V (Pi.single 2 1) 1 := by
  have hp := shares_mem β V
  obtain ⟨hq,hr,hc⟩ := feedback_signs hB hC hp
  have hβ : 0 < (β:ℝ) := hb
  obtain ⟨ha,hb',hc'⟩ := θ.cross_formula β V
  rw [ha,hb',hc']
  exact ⟨mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hq hβ) hp.1.1) (sub_pos.mpr hp.1.2),
    mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hβ) hp.2.1)
        (sub_pos.mpr hp.2.2),
    mul_pos (mul_pos (mul_pos hr hβ) hp.2.1) (sub_pos.mpr hp.2.2)⟩

theorem covariance_failure (hB : θ.w < θ.v) (hC : θ.t < θ.z) (hb : 0 < β) :
    (∀ V, 0 < payoffCrowdingCovariance θ.tree β V 1 0 ∧
      0 < payoffCrowdingCovariance θ.tree β V 2 1) ∧ ¬ CovarianceOnBox θ.tree β := by
  have hf (V : Valuation Classes) (s r : Classes)
      (h : fderiv ℝ (assessment θ.tree β) V (Pi.single r 1) s < 0) :
      0 < payoffCrowdingCovariance θ.tree β V s r := by
    rw [assessment_partial_eq_neg_cov] at h
    exact lt_of_not_ge fun hn => h.not_ge
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr β.coe_nonneg) hn)
  have he (V : Valuation Classes) := cross_signs hB hC hb V
  have hp (V : Valuation Classes) := hf V 1 0 (he V).1
  refine ⟨fun V => ⟨hp V,hf V 2 1 (he V).2.1⟩,fun h => ?_⟩
  exact (hp _).not_ge (h _ (assessment_mem_payoffBox θ.tree β 0) 1 0 (by decide))

end Θ

end CQL.Cycling.Robust
