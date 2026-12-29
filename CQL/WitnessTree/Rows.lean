module

public import CQL.WitnessTree.Payments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Exact positive row scaling on the given support -/

@[expose] public section
noncomputable section
namespace CQL.WitnessTree

open Regularity.Continuation Real

def factor (p : Data) (v : State) (i : Label) : ℝ :=
  15 * propensity (tree p) p.2 v i / exp ((p.2:ℝ) * v i)

theorem factor_pos (p : Data) (v : State) (i : Label) : 0 < factor p v i :=
  div_pos (mul_pos (by norm_num) (propensity_pos ..)) (exp_pos _)

def summand (p : Data) (v : State) (a : Key) (i : Label) : ℝ :=
  15 * p.1.mass (menu a) * (v i - prize p a i) / logitDenom p.2 v (items a)

theorem continuous_summand (a : Key) (i : Label) :
    Continuous (fun z : Data × State => summand z.1 z.2 a i) := by
  have hc := (continuous_coords (H := support)).comp (continuous_fst (Y := State))
  have hm := (continuous_apply (A := fun _ : Menu support => ℝ) (menu a)).comp hc.fst.fst
  have hp := (continuous_prize a i).comp (continuous_fst (Y := State))
  have hd : Continuous (fun z : Data × State => logitDenom z.1.2 z.2 (items a)) := by
    unfold logitDenom
    exact continuous_finsetSum _ fun s _ =>
      Real.continuous_exp.comp (hc.snd.mul ((continuous_apply s).comp continuous_snd))
  exact ((continuous_const.mul hm).mul (((continuous_apply i).comp continuous_snd).sub hp)).div
    hd (fun z => (denom_pos _ _ (show (items a).Nonempty from ⟨.inr a,by simp⟩)).ne')

theorem scaled_sum (p : Data) (v : State) (i : Label) :
    factor p v i * (v i - assessment (tree p) p.2 v i) =
      ∑ a : Key, if i ∈ items a then summand p v a i else 0 := by
  have he : propensity (tree p) p.2 v i * (v i - assessment (tree p) p.2 v i) =
      ∑ ω ∈ menusFor support i, p.1.mass ω * logit p.2 v ω.val i *
        (v i - payoff0 (tree p) ω.val i) := by
    rw [mul_sub,mul_comm _ (assessment _ _ _ _),assessment_mul_propensity]
    simp only [propensity,selectionMass,rewardMass,profileRewardMass,logitProfile,
      tree,Finset.sum_mul,Finset.sum_sub_distrib,mul_sub]
  rw [factor,div_mul_eq_mul_div,mul_assoc,he,Finset.mul_sum,Finset.sum_div]
  unfold menusFor
  rw [Finset.sum_filter,← Equiv.sum_comp menus]
  refine Finset.sum_congr rfl ?_
  intro a _
  change (if i ∈ items a then 15 * (p.1.mass (menu a) * logit p.2 v (items a) i *
    (v i - prize p a i)) / exp ((p.2:ℝ) * v i) else 0) = _
  split
  next h =>
    simp only [summand,logit_of_mem _ _ h]
    have hd := (denom_pos p.2 v (show (items a).Nonempty from ⟨i,h⟩)).ne'
    have hw := (exp_pos ((p.2:ℝ)*v i)).ne'
    field_simp
  next _ => simp

end CQL.WitnessTree
