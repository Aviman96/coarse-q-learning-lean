module

public import CQL.WitnessTree.Menus
public import CQL.WitnessJets.Payoffs
public import CQL.Equilibrium.ContinuationEquation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The central payoff table and auxiliary equations for every joint perturbation -/

@[expose] public section
noncomputable section
namespace CQL.WitnessTree

open Regularity.Continuation WitnessJets Real

abbrev Data := Point support
abbrev State := Valuation Label

def mainPay (h : Fin 5) (i : Fin 3) : Fin 3 → ℝ :=
  if i = 0 then if h = 0 then payT else payPair
  else if h = 1 ∨ h = 2 then payX else 0

def payment (a : Key) : Label → ℝ :=
  Sum.elim (fun i => mainPay a.1 i a.2) (fun _ => log ((a.2.val : ℝ) + 1))

def params : Parameters support where
  mass := fun _ => 1/15
  mass_pos := by intro; norm_num
  sum_mass := by
    rw [Finset.sum_const,Finset.card_univ,sizes.2]
    norm_num
  payoff := fun i => payment (menus.symm i.1) i.2.val

def center : Data := (params,1)

def prize (p : Data) (a : Key) (i : Label) : ℝ :=
  payoff0 (tree p) (items a) i

theorem prize_eq (a : Key) (s : Label) (h : s ∈ items a) :
    prize center a s = payment a s := by
  unfold prize
  refine (payoff0_of_mem (tree center) (menu a).property h).trans ?_
  change payment (menus.symm (menus a)) s = _
  rw [Equiv.symm_apply_apply]

theorem continuous_prize (a : Key) (i : Label) : Continuous (fun p => prize p a i) := by
  by_cases hi : i ∈ items a
  · have h := (continuous_coords (H := support)).fst.snd
    have hc := (continuous_apply (A := fun _ : Incidence support => ℝ)
      ⟨menu a,⟨i,hi⟩⟩).comp h
    exact hc.congr (fun p => (payoff0_of_mem (tree p) (menu a).property hi).symm)
  · exact continuous_const.congr (fun p => (payoff0_of_notMem (tree p) _ hi).symm)

def fixed (p : Data) (a : Key) : ℝ := prize p a (.inr a)

theorem central_aux (a : Key) : fixed center a = log ((a.2.val : ℝ) + 1) := by
  rw [fixed,prize_eq a _ (by simp)]
  rfl

theorem aux_assessment (p : Data) (v : State) (a : Key) :
    assessment (tree p) p.2 v (.inr a) = fixed p a := by
  have he := sum_conditionalWeight (tree p) p.2 v (.inr a)
  rw [assessment_eq_weightedSum]
  simp only [tree,aux_unique,Finset.sum_singleton] at he ⊢
  rw [he,one_mul]
  rfl

end CQL.WitnessTree
