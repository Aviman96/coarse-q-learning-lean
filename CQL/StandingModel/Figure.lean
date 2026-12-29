module

public import CQL.Core.ObjectiveReduction
public import CQL.Probability.ObjectiveReward
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Physical rows in Figure 1

In order, the alternatives are Bordeaux 2019, Chianti 2014,
Chianti 2016, Bordeaux 2013. The two labels are Bordeaux and Chianti.
-/

@[expose] public section
noncomputable section
namespace CQL.StandingModel.Figure

open MeasureTheory Probability

abbrev Wine := Fin 4
abbrev Region := Fin 2
def region : Wine → Region := ![0,1,1,0]
def amount : Wine → ℝ := ![3,0,2,1]

def first : PhysicalMenu Wine := ⟨{0,1},by decide⟩
def second : PhysicalMenu Wine := ⟨{1,2},by decide⟩
def third : PhysicalMenu Wine := ⟨{2,3},by decide⟩

def mixed : Finset Region := {0,1}
def onlyC : Finset Region := {1}

def weight (p : PhysicalMenu Wine) : ℝ :=
  (if p = first then 3/10 else 0) + (if p = second then 6/10 else 0) +
  (if p = third then 1/10 else 0)

theorem weighted (f : PhysicalMenu Wine → ℝ) :
    ∑ p, weight p * f p = 3/10 * f first + 6/10 * f second + 1/10 * f third := by
  simp [weight,add_mul,ite_mul,Finset.sum_add_distrib]

def model : ObjectiveModel Wine Region where
  classOf := region
  mass := weight
  mass_nonneg p := by unfold weight; split_ifs <;> norm_num
  sum_mass := by
    simpa only [mul_one,show 3/(10:ℝ) + 6/10 + 1/10 = 1 by norm_num] using weighted (fun _ => 1)
  implementation := uniformKernel region
  mean := amount

theorem physical (p : PhysicalMenu Wine) :
    model.mass p = if p = first then 3/10 else if p = second then 6/10 else
      if p = third then 1/10 else 0 := by
  have ha : first ≠ second := by decide
  have hb : first ≠ third := by decide
  have hc : second ≠ third := by decide
  change weight p = _
  unfold weight
  by_cases h : p = first
  · subst p
    simp [ha,hb]
  by_cases k : p = second
  · subst p
    simp [h,hc]
  simp [h,k]

theorem images :
    first.val.image region = mixed ∧ second.val.image region = onlyC ∧
    third.val.image region = mixed := by decide

theorem all_active (s : Region) : s ∈ model.activeLabels := by
  refine (model.mem_activeLabels s).mpr ⟨first,?_,?_⟩
  · rw [physical,ite_eq_left rfl]
    norm_num
  change s ∈ first.val.image region
  rw [images.1]
  fin_cases s <;> decide

def laws : RewardLaws Wine where
  law a := Measure.dirac (amount a)
  probability _ := inferInstance

theorem moments : RewardMoments model laws 9 := by
  constructor
  · intro a
    exact integrable_dirac (by simp)
  · intro a
    change (∫ r : ℝ, r^2 ∂Measure.dirac (amount a)) ≤ 9
    rw [integral_dirac]
    fin_cases a <;> norm_num [amount]
  · intro a
    exact integral_dirac _ _

end CQL.StandingModel.Figure
