module

public import CQL.ShiftGraph.FiniteSums
public import CQL.Critical.GenericCritical

/-!
# An affine line in incidence payoffs

The real coordinate of the state plane represents sensitivity. It
varies independently of the nonnegative payoff translation magnitude.
Only the menu scores use the real coordinate as a multiplier.
-/

@[expose] public section
noncomputable section
namespace CQL.ShiftGraph
open CQL.RealExp CQL.Folds CQL.Critical Set Filter MeasureTheory
open scoped NNReal Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    (m : PositiveSimplex (Menu H)) (π d : Incidence H → ℝ)

def along (t : ℝ≥0) : ReducedTree S := ⟨H,table m (π + (t:ℝ) • d)⟩

omit [DecidableEq S] in
theorem state_form (i : S) : Form (fun _ (x : Plane S) => x.1 i) :=
  Form.linear ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Valuation S) ℝ))

omit [DecidableEq S] in
theorem vertical_form : Form (fun _ (x : Plane S) => x.2) :=
  Form.linear (ContinuousLinearMap.snd ℝ (Valuation S) ℝ)

omit [DecidableEq S] in
theorem score_form (i : S) :
    Form (fun _ (x : Plane S) => Real.exp (((1:Sensitivity):ℝ) * (x.2 • x.1) i)) := by
  exact ((Form.const ((1:Sensitivity):ℝ)).mul (vertical_form.mul (state_form i))).exp

omit [DecidableEq S] in
theorem denominator_form (ω : Finset S) :
    Form (fun _ (x : Plane S) => logitDenom 1 (x.2 • x.1) ω) := by
  unfold logitDenom
  exact Form.sum ω fun i _ => score_form i

theorem logit_form (ω : Menu H) (i : S) (hi : i ∈ ω.val) :
    Form (fun _ (x : Plane S) => logit 1 (x.2 • x.1) ω.val i) := by
  simp only [logit_of_mem _ _ hi]
  exact (score_form i).div (denominator_form ω.val)
    (fun _ _ => (denom_pos _ _ (H.menu_ne _ ω.property)).ne')

theorem payoff_form (ω : Menu H) (i : S) (hi : i ∈ ω.val) :
    Form (fun t (_ : Plane S) => payoff0 (along m π d t) ω.val i) := by
  let k : Incidence H := ⟨ω,⟨i,hi⟩⟩
  have he (t : ℝ≥0) :
      payoff0 (along m π d t) ω.val i = π k + (t:ℝ) * d k := by
    rw [payoff0_of_mem (along m π d t) ω.property hi]
    rfl
  simp only [he]
  exact (Form.const _).add (Form.base.mul (Form.const _))

end CQL.ShiftGraph
