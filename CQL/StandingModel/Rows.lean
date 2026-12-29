module

public import CQL.StandingModel.Figure
import Mathlib.Tactic.NormNum

/-! # The pushed masses and the conditional row means -/

@[expose] public section
noncomputable section
namespace CQL.StandingModel.Figure

open MeasureTheory Probability

theorem aggregate (w : Finset Region) (f : PhysicalMenu Wine → ℝ) :
    (∑ p : PhysicalMenu Wine with p.val.image region = w, weight p * f p) =
      3/10 * (if mixed = w then f first else 0) +
      6/10 * (if onlyC = w then f second else 0) +
      1/10 * (if mixed = w then f third else 0) := by
  rw [Finset.sum_filter]
  have h (p : PhysicalMenu Wine) :
      (if p.val.image region = w then weight p * f p else 0) =
      weight p * (if p.val.image region = w then f p else 0) := by split <;> simp
  simp_rw [h]
  rw [weighted,images.1,images.2.1,images.2.2]

theorem masses (w : Finset Region) :
    rawMenuMass model w = if mixed = w then 4/10 else if onlyC = w then 6/10 else 0 := by
  have he : rawMenuMass model w =
      3/10 * (if mixed = w then 1 else 0) +
      6/10 * (if onlyC = w then 1 else 0) +
      1/10 * (if mixed = w then 1 else 0) := by
    have hout := aggregate w (fun _ => 1)
    simp only [mul_one] at hout
    exact hout
  have hn : onlyC ≠ mixed := by decide
  rw [he]
  by_cases h : mixed = w
  · subst w
    norm_num [hn]
  by_cases h' : onlyC = w <;> norm_num [h,h']

theorem representatives_exact :
    representatives region first 0 = {0} ∧ representatives region first 1 = {1} ∧
    representatives region second 1 = {1,2} ∧
    representatives region third 0 = {3} ∧ representatives region third 1 = {2} := by decide

def row (s : Region) (p : PhysicalMenu Wine) :=
  physicalMean (uniformKernel region) amount p s

theorem rows :
    row 0 first = 3 ∧ row 1 first = 0 ∧ row 1 second = 1 ∧
    row 0 third = 1 ∧ row 1 third = 2 := by
  obtain ⟨a,b,c,d,e⟩ := representatives_exact
  norm_num [row,physicalMean_uniform,a,b,c,d,e,amount]

theorem mean_formula (w : Finset Region) (s : Region) :
    rawMean model w s =
      (3/10 * (if mixed = w then row s first else 0) +
       6/10 * (if onlyC = w then row s second else 0) +
       1/10 * (if mixed = w then row s third else 0)) / rawMenuMass model w :=
  congrArg (· / rawMenuMass model w) (aggregate w (row s))

theorem means :
    rawMean model mixed 0 = 5/2 ∧ rawMean model mixed 1 = 1/2 ∧
      rawMean model onlyC 1 = 1 := by
  have hn : onlyC ≠ mixed := by decide
  obtain ⟨a,b,c,d,e⟩ := rows
  norm_num [mean_formula,masses,hn,Ne.symm hn,a,b,c,d,e]

end CQL.StandingModel.Figure
