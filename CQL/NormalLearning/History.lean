module

public import CQL.NormalLearning.Scalar

/-! # Finite histories with arbitrary realized rewards -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace CQL.NormalLearning

abbrev Noise (S : Type*) := {v : S → ℝ≥0 // ∀ s, 0 < v s}

variable {S : Type*} [DecidableEq S]
  (v : Noise S) (κ : Prior S) (v₀ : Valuation S) (c : ℕ → S) (r : ℕ → ℝ)

def weight (κ : Prior S) (c : ℕ → S) (k : ℕ) (s : S) : ℝ≥0 :=
  ⟨κ.val s + visitsBefore c k s,(prior_add_visitsBefore_pos κ c k s).le⟩

theorem weight_pos (k : ℕ) (s : S) : 0 < weight κ c k s :=
  NNReal.coe_pos.mp (prior_add_visitsBefore_pos κ c k s)

theorem weight_coe (k : ℕ) (s : S) :
    (weight κ c k s : ℝ) = κ.val s + visitsBefore c k s := rfl

theorem weight_next (k : ℕ) (s : S) :
    weight κ c (k+1) s = if c k = s then weight κ c k s + 1 else weight κ c k s := by
  apply NNReal.eq
  by_cases h : c k = s <;>
    simp [weight_coe, visitsBefore_succ, visitIndicator, h, ← add_assoc]

def varianceAt (v : Noise S) (κ : Prior S) (c : ℕ → S) (k : ℕ) (s : S) : ℝ≥0 :=
  v.val s / weight κ c k s

theorem variance_pos (k : ℕ) (s : S) : 0 < varianceAt v κ c k s :=
  div_pos (v.property s) (weight_pos κ c k s)

def kernel (v : Noise S) (κ : Prior S) (v₀ : Valuation S)
    (c : ℕ → S) (r : ℕ → ℝ) (k : ℕ) (s : S) :=
  gaussianPDFReal (learningValuation κ v₀ c r k s) (varianceAt v κ c k s)

def priorDensity (v : Noise S) (κ : Prior S) (v₀ : Valuation S) (s : S) :=
  gaussianPDFReal (v₀ s) (v.val s / ⟨κ.val s,(κ.property s).le⟩)

def localEvidence (v : Noise S) (κ : Prior S) (v₀ : Valuation S)
    (c : ℕ → S) (r : ℕ → ℝ) (k : ℕ) (s : S) (x : ℝ) :=
  priorDensity v κ v₀ s x *
    ∏ j ∈ Finset.range k, if c j = s then gaussianPDFReal x (v.val s) (r j) else 1

theorem kernel_pos (k : ℕ) (s : S) (x : ℝ) : 0 < kernel v κ v₀ c r k s x :=
  gaussianPDFReal_pos _ _ _ (variance_pos v κ c k s).ne'

theorem initial (s : S) : kernel v κ v₀ c r 0 s = priorDensity v κ v₀ s := by
  have he : weight κ c 0 s = ⟨κ.val s,(κ.property s).le⟩ := by
    apply NNReal.eq
    simp [weight]
  rw [kernel,varianceAt,he,learningValuation_zero,priorDensity]

theorem local_factor (s : S) (k : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, localEvidence v κ v₀ c r k s x = a * kernel v κ v₀ c r k s x := by
  induction k with
  | zero =>
    exact ⟨1,one_pos,fun x => by simp [localEvidence,initial]⟩
  | succ k ih =>
    obtain ⟨a,ha,he⟩ := ih
    have hu (x : ℝ) : localEvidence v κ v₀ c r (k+1) s x =
        a * kernel v κ v₀ c r k s x *
        (if c k = s then gaussianPDFReal x (v.val s) (r k) else 1) := by
      rw [← he x,localEvidence,localEvidence,Finset.prod_range_succ,mul_assoc]
    by_cases h : c k = s
    · obtain ⟨b,hb,hb'⟩ := one_step (v.property s) (weight_pos κ c k s)
        (learningValuation κ v₀ c r k s) (r k)
      refine ⟨a*b,mul_pos ha hb,fun x => ?_⟩
      rw [hu,ite_eq_left h,mul_assoc]
      have e : learningValuation κ v₀ c r (k+1) s =
          learningValuation κ v₀ c r k s + 1/((weight κ c k s : ℝ)+1) *
          (r k - learningValuation κ v₀ c r k s) := by
        rw [learningValuation_succ,visitIndicator,ite_eq_left h,one_mul]
        rfl
      rw [kernel,kernel,varianceAt,varianceAt,weight_next,ite_eq_left h,e,hb' x,mul_assoc]
    · refine ⟨a,ha,fun x => ?_⟩
      rw [hu,ite_eq_right h,mul_one]
      simp only [kernel,varianceAt,weight_next,ite_eq_right h,learningValuation_succ,visitIndicator,
        zero_mul,add_zero]

end CQL.NormalLearning
