module

public import CQL.Bayesian.Stick
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A Dirichlet law on a finite alphabet

We use the independent beta stick construction, in any chosen order.
The coordinates outside the current alphabet are zero. No choice of
ordering is needed in the updating and moment statements. A singleton
alphabet has the unique point mass, without a zero beta parameter.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian
open ProbabilityTheory MeasureTheory
open scoped ENNReal

variable {Y : Type*} [DecidableEq Y]

def massOn (a : Y → ℝ) (s : Finset Y) := ∑ i ∈ s, a i

def raiseShape (a : Y → ℝ) (i : Y) (j : Y) := a j + if j = i then 1 else 0

inductive Dirichlet (a : Y → ℝ) : Finset Y → Measure (Y → ℝ) → Prop where
  | point (i : Y) : Dirichlet a {i} (Measure.dirac (Pi.single i 1))
  | insert {s : Finset Y} {μ : Measure (Y → ℝ)}
      (i : Y) (hi : i ∉ s) (hs : s.Nonempty) (h : Dirichlet a s μ) :
      Dirichlet a (insert i s) (stickLaw i (a i) (massOn a s) μ)

variable {a b : Y → ℝ} {s : Finset Y} {μ : Measure (Y → ℝ)} {i : Y}

omit [DecidableEq Y] in
theorem mass_pos (ha : ∀ i, 0 < a i) (hs : s.Nonempty) : 0 < massOn a s :=
  Finset.sum_pos (fun i _ => ha i) hs

theorem mass_insert (a : Y → ℝ) (hi : i ∉ s) : massOn a (insert i s) = a i + massOn a s :=
  Finset.sum_insert hi

theorem mass_raise (a : Y → ℝ) (hi : i ∈ s) : massOn (raiseShape a i) s = massOn a s + 1 := by
  simp [massOn,raiseShape,Finset.sum_add_distrib,hi]

theorem raise_pos (ha : ∀ i, 0 < a i) (i j : Y) : 0 < raiseShape a i j :=
  add_pos_of_pos_of_nonneg (ha j) (by split <;> simp)

theorem Dirichlet.exists_law (a : Y → ℝ) (hs : s.Nonempty) :
    ∃ μ, Dirichlet a s μ := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert i s hi ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · exact ⟨_,Dirichlet.point i⟩
    obtain ⟨μ,hμ⟩ := ih hn
    exact ⟨_,Dirichlet.insert i hi hn hμ⟩

theorem Dirichlet.congr (h : Dirichlet a s μ) (he : ∀ j ∈ s, a j = b j) :
    Dirichlet b s μ := by
  induction h with
  | point i => exact .point i
  | @insert s μ i hi hs _ ih =>
    have hh : ∀ j ∈ s, a j = b j := fun j hj => he j (Finset.mem_insert_of_mem hj)
    have hm : massOn a s = massOn b s := Finset.sum_congr rfl hh
    rw [hm,he i (Finset.mem_insert_self _ _)]
    exact .insert i hi hs (ih hh)

theorem Dirichlet.probability (h : Dirichlet a s μ) (ha : ∀ j, 0 < a j) :
    IsProbabilityMeasure μ := by
  induction h with
  | point i => infer_instance
  | @insert s μ i hi hs _ ih =>
    let _ := ih
    let _ := isProbabilityMeasureBeta (ha i) (mass_pos ha hs)
    exact (Measure.isProbabilityMeasure_map_iff (measurable_stick i).aemeasurable).mpr
      inferInstance

end CQL.Bayesian
