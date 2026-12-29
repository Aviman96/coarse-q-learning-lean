module

public import CQL.NormalLearning.Posterior

/-! # Exact conditional moments on the original visit-count clock -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ProbabilityTheory Topology
namespace CQL.NormalLearning

variable {S : Type*} [Fintype S] [DecidableEq S]
  (v : Noise S) (κ : Prior S) (v₀ : Valuation S) (c : ℕ → S) (r : ℕ → ℝ)

def estimate (v : Noise S) (κ : Prior S) (v₀ : Valuation S)
    (c : ℕ → S) (r : ℕ → ℝ) (k : ℕ) (s : S) : ℝ :=
  ∫ u, u ∂belief v κ v₀ c r k s

def uncertainty (v : Noise S) (κ : Prior S) (v₀ : Valuation S)
    (c : ℕ → S) (r : ℕ → ℝ) (k : ℕ) (s : S) : ℝ :=
  Var[id; belief v κ v₀ c r k s]

theorem estimate_eq (k : ℕ) :
    estimate v κ v₀ c r k = learningValuation κ v₀ c r k := by
  funext s
  rw [estimate,belief_eq,integral_id_gaussianReal]

theorem estimate_formula (k : ℕ) (s : S) :
    estimate v κ v₀ c r k s =
      (κ.val s * v₀ s + ∑ j ∈ Finset.range k, visitIndicator c j s * r j) /
        (κ.val s + visitsBefore c k s) := by
  rw [estimate_eq,learningValuation_eq_sampleAverage]

theorem initial_estimate : estimate v κ v₀ c r 0 = v₀ := by
  rw [estimate_eq,learningValuation_zero]

theorem update (k : ℕ) (s : S) :
    estimate v κ v₀ c r (k+1) s = estimate v κ v₀ c r k s +
      visitIndicator c k s * gain κ c k s * (r k - estimate v κ v₀ c r k s) := by
  rw [estimate_eq,estimate_eq,learningValuation_succ]

theorem uncertainty_formula (k : ℕ) (s : S) :
    uncertainty v κ v₀ c r k s = (v.val s : ℝ) / (κ.val s + visitsBefore c k s) := by
  rw [uncertainty,belief_eq,variance_id_gaussianReal,varianceAt,NNReal.coe_div,weight_coe]

theorem uncertainty_next (k : ℕ) (s : S) :
    (c k = s → uncertainty v κ v₀ c r (k+1) s < uncertainty v κ v₀ c r k s) ∧
    (c k ≠ s → uncertainty v κ v₀ c r (k+1) s = uncertainty v κ v₀ c r k s) := by
  rw [uncertainty_formula,uncertainty_formula,visitsBefore_succ,← add_assoc,visitIndicator]
  constructor
  · intro h
    rw [ite_eq_left h]
    exact div_lt_div_of_pos_left (NNReal.coe_pos.mpr (v.property s))
      (prior_add_visitsBefore_pos κ c k s) (lt_add_one _)
  · intro h
    rw [ite_eq_right h,add_zero]

theorem vanishing (s : S) (h : Tendsto (fun k => visitsBefore c k s) atTop atTop) :
    Tendsto (fun k => uncertainty v κ v₀ c r k s) atTop (𝓝 0) := by
  simp only [uncertainty_formula]
  exact (tendsto_atTop_add_const_left atTop (κ.val s)
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp h)).const_div_atTop _

end CQL.NormalLearning
