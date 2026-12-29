module

public import CQL.Equilibrium.ExpTerms
public import CQL.Folds.GenericFolds

/-!
# Real exponential formulas along a payoff ray

The nonnegative scalar is the magnitude of the translation. The
variable in the normed space is the state and sensitivity together.
Inverses are admitted only when nowhere singular. This restriction
is needed for differentiation, even though the projection theorem
also permits total division.
-/

@[expose] public section
noncomputable section
namespace CQL.ShiftGraph
open CQL.RealExp Set Filter
open scoped NNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

inductive Form : (ℝ≥0 → E → ℝ) → Prop where
  | const (a : ℝ) : Form (fun _ _ => a)
  | base : Form (fun t _ => (t:ℝ))
  | linear (L : E →L[ℝ] ℝ) : Form (fun _ x => L x)
  | add {f g} : Form f → Form g → Form (fun t x => f t x + g t x)
  | sub {f g} : Form f → Form g → Form (fun t x => f t x - g t x)
  | mul {f g} : Form f → Form g → Form (fun t x => f t x * g t x)
  | inv {f} : Form f → (∀ t x, f t x ≠ 0) → Form (fun t x => (f t x)⁻¹)
  | exp {f} : Form f → Form (fun t x => Real.exp (f t x))

variable {f g : ℝ≥0 → E → ℝ}

theorem Form.div (hf : Form f) (hg : Form g) (h : ∀ t x, g t x ≠ 0) :
    Form (fun t x => f t x / g t x) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

theorem Form.diff (hf : Form f) (t : ℝ≥0) : Differentiable ℝ (f t) := by
  induction hf with
  | const a => exact differentiable_const _
  | base => exact differentiable_const _
  | linear L => exact L.differentiable
  | add _ _ u v => exact u.add v
  | sub _ _ u v => exact u.sub v
  | mul _ _ u v => exact u.mul v
  | inv _ h u => exact u.inv (h t)
  | exp _ u => exact u.exp

variable {I : Type*}

theorem Form.term (hf : Form f) (u : Domain I → E)
    (hu : ∀ L : E →L[ℝ] ℝ, Term (fun x => L (u x))) :
    Term (fun x => f x.1 (u x)) := by
  induction hf with
  | const a => exact Term.parameter a
  | base => exact Term.base
  | linear L => exact hu L
  | add _ _ u v => exact u.add v
  | sub _ _ u v => exact u.sub v
  | mul _ _ u v => exact u.mul v
  | inv _ _ v => simpa only [one_div] using (Term.parameter 1).div v
  | exp _ v => exact v.exp

end CQL.ShiftGraph
