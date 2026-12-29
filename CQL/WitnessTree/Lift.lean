module

public import CQL.WitnessTree.Groups
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-! # Exact elimination, including the two separate arguments at every parameter -/

@[expose] public section
noncomputable section
namespace CQL.WitnessTree

open Regularity.Continuation
abbrev Triple := ℝ × ℝ × ℝ

def coord (z : Triple) : Fin 3 → ℝ := ![z.1,z.2.1,z.2.2]
def embed (p : Data) (z : Triple) : State := Sum.elim (coord z) (fixed p)
def project (v : State) : Triple := (v (.inl 0),v (.inl 1),v (.inl 2))

@[simp] theorem project_embed (p : Data) (z : Triple) : project (embed p z) = z := rfl
@[simp] theorem embed_left (p : Data) (z : Triple) (i : Fin 3) :
    embed p z (.inl i) = coord z i := rfl
@[simp] theorem embed_right (p : Data) (z : Triple) (a : Key) :
    embed p z (.inr a) = fixed p a := rfl

theorem continuous_embed : Continuous (fun q : Data × Triple => embed q.1 q.2) := by
  apply continuous_pi
  rintro (i|a)
  · simp only [embed_left]
    fin_cases i <;> simp [coord] <;> fun_prop
  · exact (continuous_prize a (.inr a)).comp continuous_fst

theorem necessary_lift {p : Data} {v : State} (h : IsSVE (tree p) p.2 v) :
    v = embed p (project v) := by
  funext s
  rcases s with i|a
  · fin_cases i <;> rfl
  · exact (congrFun h (.inr a)).trans (aux_assessment ..)

def topRow (p : Data) (t x y : ℝ) : ℝ := row p (embed p (t,x,y)) 0
def leftRow (p : Data) (t x : ℝ) : ℝ := row p (embed p (t,x,0)) 1
def rightRow (p : Data) (t y : ℝ) : ℝ := row p (embed p (t,0,y)) 2

theorem sparse (p : Data) (t x y : ℝ) :
    row p (embed p (t,x,y)) 1 = leftRow p t x ∧
    row p (embed p (t,x,y)) 2 = rightRow p t y := by
  unfold leftRow rightRow
  constructor
  · rw [(rows p _).2.1,(rows p (embed p (t,x,0))).2.1]
    refine congrArg₂ (· + ·) ?_ ?_
    all_goals
      refine block_congr _ (by decide) ?_ (fun j => rfl)
      intro i hi
      fin_cases i <;> first | rfl | exact absurd hi (by decide)
  · rw [(rows p _).2.2,(rows p (embed p (t,0,y))).2.2]
    refine congrArg₂ (· + ·) ?_ ?_
    all_goals
      refine block_congr _ (by decide) ?_ (fun j => rfl)
      intro i hi
      fin_cases i <;> first | rfl | exact absurd hi (by decide)

theorem joint_continuity :
    Continuous (fun q : Data × Triple => topRow q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
    Continuous (fun q : Data × ℝ × ℝ => leftRow q.1 q.2.1 q.2.2) ∧
    Continuous (fun q : Data × ℝ × ℝ => rightRow q.1 q.2.1 q.2.2) := by
  have hh (i : Fin 3) := (row_continuous i).comp (continuous_fst.prodMk continuous_embed)
  refine ⟨hh 0, (hh 1).comp (f := fun q : Data × ℝ × ℝ => (q.1,q.2.1,q.2.2,0)) ?_,
    (hh 2).comp (f := fun q : Data × ℝ × ℝ => (q.1,q.2.1,0,q.2.2)) ?_⟩ <;> fun_prop

theorem row_zero (p : Data) (v : State) (i : Fin 3) :
    row p v i = 0 ↔ v (.inl i) = assessment (tree p) p.2 v (.inl i) := by
  rw [row_eq,mul_eq_zero,or_iff_right (factor_pos ..).ne',sub_eq_zero]

theorem reduced (p : Data) (t x y : ℝ) :
    IsSVE (tree p) p.2 (embed p (t,x,y)) ↔
      topRow p t x y = 0 ∧ leftRow p t x = 0 ∧ rightRow p t y = 0 := by
  rw [← (sparse p t x y).1,← (sparse p t x y).2,topRow,row_zero,row_zero,row_zero]
  constructor
  · intro h
    exact ⟨congrFun h _,congrFun h _,congrFun h _⟩
  · rintro ⟨ht,hx,hy⟩
    funext s
    rcases s with i|a
    · fin_cases i
      · exact ht
      · exact hx
      · exact hy
    · exact (aux_assessment p _ a).symm

end CQL.WitnessTree
