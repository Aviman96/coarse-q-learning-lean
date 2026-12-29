module

public import CQL.NormalLearning.History
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Pointwise normalization of the joint parameter density -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace CQL.NormalLearning

variable {S : Type*} [DecidableEq S] [Fintype S]
  (v : Noise S) (κ : Prior S) (v₀ : Valuation S) (c : ℕ → S) (r : ℕ → ℝ)

def joint (v : Noise S) (κ : Prior S) (v₀ : Valuation S)
    (c : ℕ → S) (r : ℕ → ℝ) (k : ℕ) (u : S → ℝ) :=
  ∏ s, kernel v κ v₀ c r k s (u s)

/-- Independent prior times the actual class-by-class observation likelihood. -/
def raw (v : Noise S) (κ : Prior S) (v₀ : Valuation S)
    (c : ℕ → S) (r : ℕ → ℝ) (k : ℕ) (u : S → ℝ) :=
  (∏ s, priorDensity v κ v₀ s (u s)) *
    ∏ j ∈ Finset.range k, gaussianPDFReal (u (c j)) (v.val (c j)) (r j)

theorem split_likelihood (k : ℕ) (u : S → ℝ) :
    raw v κ v₀ c r k u = ∏ s, localEvidence v κ v₀ c r k s (u s) := by
  simp only [raw,localEvidence,Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp

theorem joint_factor (k : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ u, raw v κ v₀ c r k u = a * joint v κ v₀ c r k u := by
  choose a ha he using fun s => local_factor v κ v₀ c r s k
  refine ⟨∏ s, a s, Finset.prod_pos (fun s _ => ha s), fun u => ?_⟩
  rw [split_likelihood,joint,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun s _ => he s (u s)

theorem joint_pos (k : ℕ) (u : S → ℝ) : 0 < joint v κ v₀ c r k u :=
  Finset.prod_pos (fun s _ => kernel_pos v κ v₀ c r k s (u s))

theorem joint_integrable (k : ℕ) : Integrable (joint v κ v₀ c r k) :=
  Integrable.fintype_prod (f := kernel v κ v₀ c r k) (μ := fun _ => volume)
    (fun _ => integrable_gaussianPDFReal _ _)

theorem normalized (k : ℕ) : (∫ u, joint v κ v₀ c r k u) = 1 := by
  unfold joint
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : S => ℝ) (kernel v κ v₀ c r k)]
  exact Finset.prod_eq_one fun s _ =>
    integral_gaussianPDFReal_eq_one _ (variance_pos v κ c k s).ne'

/-- The factor d absorbs any positive history weight independent of the
unknown means, including the probability of drawing menus and actions. -/
theorem pointwise (k : ℕ) {d : ℝ} (hd : 0 < d) :
    let L := fun u => d * raw v κ v₀ c r k u
    Integrable L ∧ (∀ u, 0 < L u) ∧ 0 < (∫ u, L u) ∧
      ∀ u, L u / (∫ z, L z) = joint v κ v₀ c r k u := by
  obtain ⟨a,ha,he⟩ := joint_factor v κ v₀ c r k
  intro L
  have e : L = fun u => d * a * joint v κ v₀ c r k u :=
    funext fun u => by dsimp only [L]; rw [he,mul_assoc]
  rw [e]
  have hi : (∫ u, d * a * joint v κ v₀ c r k u) = d*a := by
    rw [integral_const_mul,normalized,mul_one]
  rw [hi]
  refine ⟨(joint_integrable v κ v₀ c r k).const_mul _,fun u =>
    mul_pos (mul_pos hd ha) (joint_pos v κ v₀ c r k u),mul_pos hd ha,fun u => ?_⟩
  exact mul_div_cancel_left₀ _ (mul_pos hd ha).ne'

end CQL.NormalLearning
