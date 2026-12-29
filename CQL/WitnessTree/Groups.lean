module

public import CQL.WitnessTree.Rows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The three groups for T and the two groups for each remaining coordinate -/

@[expose] public section
noncomputable section
namespace CQL.WitnessTree

open Regularity.Continuation Real

def block (p : Data) (v : State) (i : Fin 3) (h : Fin 5) : ℝ :=
  ∑ j : Fin 3, summand p v (h,j) (.inl i)

def row (p : Data) (v : State) (i : Fin 3) : ℝ :=
  ∑ h : Fin 5, if i ∈ group h then block p v i h else 0

theorem row_eq (p : Data) (v : State) (i : Fin 3) :
    row p v i = factor p v (.inl i) * (v (.inl i) - assessment (tree p) p.2 v (.inl i)) := by
  rw [scaled_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hi : i ∈ group h <;> simp [hi,block]

theorem row_continuous (i : Fin 3) :
    Continuous (fun z : Data × State => row z.1 z.2 i) := by
  unfold row
  apply continuous_finsetSum
  intro h _
  by_cases hi : i ∈ group h
  · simp only [ite_eq_left hi,block]
    exact continuous_finsetSum _ fun j _ => continuous_summand (h,j) (.inl i)
  · simp only [ite_eq_right hi]
    exact continuous_const

theorem rows (p : Data) (v : State) :
    row p v 0 = block p v 0 0 + block p v 0 3 + block p v 0 4 ∧
    row p v 1 = block p v 1 1 + block p v 1 3 ∧
    row p v 2 = block p v 2 2 + block p v 2 4 := by
  norm_num [row,Fin.sum_univ_succ,group,add_assoc]

def score (p : Data) (v : State) (h : Fin 5) : ℝ :=
  ∑ i ∈ group h, exp ((p.2:ℝ) * v (.inl i))

theorem denominator (p : Data) (v : State) (a : Key) :
    logitDenom p.2 v (items a) = score p v a.1 + exp ((p.2:ℝ) * v (.inr a)) := by
  unfold logitDenom items score
  rw [Finset.sum_insert (by simp),Finset.sum_image (Sum.inl_injective.injOn),add_comm]

theorem block_congr (p : Data) {v w : State} {i : Fin 3} {h : Fin 5} (hi : i ∈ group h)
    (hu : ∀ s ∈ group h, v (.inl s) = w (.inl s))
    (ha : ∀ j, v (.inr (h,j)) = w (.inr (h,j))) : block p v i h = block p w i h := by
  have he : score p v h = score p w h := by
    exact Finset.sum_congr rfl fun s hs => by rw [hu s hs]
  apply Finset.sum_congr rfl
  intro j _
  unfold summand
  rw [denominator,denominator,hu i hi,he,ha j]

theorem block_at_center (v : State) {i : Fin 3} {h : Fin 5} (hi : i ∈ group h)
    (ha : ∀ a, v (.inr a) = fixed center a) :
    block center v i h =
      v (.inl i) * WitnessJets.A (score center v h) -
        WitnessJets.B (mainPay h i) (score center v h) := by
  rw [WitnessJets.A,WitnessJets.B,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hx : 0 < (j.val : ℝ) + 1 := by positivity
  have hp : (center.2:ℝ) = 1 := by simp [center]
  have hm : center.1.mass (menu (h,j)) = 1/15 := rfl
  rw [summand,denominator,ha,central_aux,hp,one_mul,exp_log hx,hm,
    prize_eq _ _ ((main_mem _ i).mpr hi)]
  change 15 * (1/15) * (v (.inl i) - mainPay h i j) / _ = _
  ring

end CQL.WitnessTree
