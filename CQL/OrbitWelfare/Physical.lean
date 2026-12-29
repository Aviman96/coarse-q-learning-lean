module

public import CQL.Examples.RobustTree
public import CQL.Dynamics.TreeRelabel
public import CQL.Probability.PersistentSampling
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Actual dates in the three-menu experiment

The menu indicator groups all physical menus with a given relabeled
class menu. The response indicator counts only actual choices of B.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology
namespace CQL.Cycling.Robust.Record
open Probability

universe a i w
variable {A : Type a} {I : Type i} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  {Ω : Type w} (D : ObjectiveModel A I) (e : D.ActiveClass ≃ Classes)

def display (p : PhysicalMenu A) : Finset Classes :=
  (D.classMenu p).image e

def seen (m : Finset Classes) (p : PhysicalMenu A) : ℝ :=
  if display D e p = m then 1 else 0

def choseB (m : Finset Classes) (p : PhysicalMenu A) (s : I) : ℝ :=
  if display D e p = m ∧ s = (e.symm 1).val then 1 else 0

def share (X : Draws Ω A I) (x : Ω) (m : Finset Classes) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, choseB D e m (X.menu k x) (X.choice k x)) / n

def pair (X : Draws Ω A I) (x : Ω) (n : ℕ) : ℝ × ℝ :=
  (share D e X x ab n, share D e X x bc n)

variable {D e} {θ : Θ}

theorem display_iff (p : PhysicalMenu A) (m : Finset Classes) :
    display D e p = m ↔ D.classMenu p = m.image e.symm := by
  constructor
  · intro h
    rw [← h, display, Finset.image_image]
    simp
  · intro h
    rw [display,h,Finset.image_image]
    simp

theorem seen_mass (rel : TableRelabel D.reducedTree θ.tree e) (m : Finset Classes) :
    (∑ p, D.mass p * seen D e m p) = mass0 θ.tree m := by
  have he : (m.image e.symm).image e = m := by rw [Finset.image_image]; simp
  have h := rel.1 (m.image e.symm)
  rw [D.reduced_mass0, he] at h
  rw [← h,ObjectiveModel.fiberMass,ObjectiveModel.fiber,Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ => by simp [seen,display_iff]

theorem supported (rel : TableRelabel D.reducedTree θ.tree e) (p : PhysicalMenu A)
    (hp : 0 < D.mass p) : display D e p ∈ support.menus := by
  have h : 0 < mass0 D.reducedTree (D.classMenu p) := by
    rw [D.reduced_mass0]
    exact (D.fiberMass_pos_iff _).2 ⟨p,rfl,hp⟩
  rw [rel.1] at h
  exact (mass0_pos_iff _ _).mp h

theorem decompose (rel : TableRelabel D.reducedTree θ.tree e) (p : PhysicalMenu A)
    (hp : 0 < D.mass p) (s : D.ActiveClass) (hs : s ∈ D.classMenu p) :
    choseB D e ab p s.val = seen D e ab p - (if s.val = (e.symm 0).val then 1 else 0) ∧
    choseB D e bc p s.val = seen D e bc p + seen D e onlyC p -
      (if s.val = (e.symm 2).val then 1 else 0) := by
  have hi (j : Classes) : s.val = (e.symm j).val ↔ e s = j :=
    Subtype.val_inj.trans e.eq_symm_apply
  have he := supported rel p hp
  have hx : e s ∈ display D e p := Finset.mem_image_of_mem e hs
  change display D e p ∈ ({ab,bc,onlyC} : Finset (Finset Classes)) at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  simp only [choseB,seen,hi]
  generalize display D e p = m at he hx ⊢
  generalize e s = j at hx ⊢
  have hab : ab ≠ bc := by decide
  have hac : ab ≠ onlyC := by decide
  have hbc : bc ≠ onlyC := by decide
  rcases he with rfl | rfl | rfl <;> fin_cases j <;>
    first | (exfalso; revert hx; decide) | norm_num [hab,hac,hbc,hab.symm,hac.symm,hbc.symm]

end CQL.Cycling.Robust.Record
