module

public import CQL.Hopf.Variation
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! # Returning from the angular clock to the original learning time -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter
open scoped Topology

structure Clock (v : ℝ → ℝ) (T : ℝ ≃o ℝ) : Prop where
  zero : T 0 = 0
  deriv : ∀ t, HasDerivAt T (v t)⁻¹ t
  inverse : ∀ u, HasDerivAt T.symm (v (T.symm u)) u

theorem clock_exists (v : ℝ → ℝ) (hv : Continuous v)
    (hb : ∀ t, v t ∈ Ioo (1/2) 2) : ∃ T, Clock v T := by
  let f (t : ℝ) := ∫ u in (0:ℝ)..t, (v u)⁻¹
  have hp (t) : 0 < v t := by linarith [(hb t).1]
  have hi (t) : 1/2 < (v t)⁻¹ := by
    rw [← one_div,div_lt_div_iff₀ (by norm_num : (0:ℝ) < 2) (hp t)]
    linarith [(hb t).2]
  have hd (t) : HasDerivAt f (v t)⁻¹ t := primitive_deriv (hv.inv₀ (fun t => (hp t).ne')) t
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hm : StrictMono f := strictMono_of_hasDerivAt_pos hd (fun t => inv_pos.mpr (hp t))
  have hf0 : f 0 = 0 := by simp [f]
  have sur : Function.Surjective f := by
    have hmono : Monotone (fun u => f u - u/2) := monotone_of_hasDerivAt_nonneg
      (fun t => (hd t).sub ((hasDerivAt_id' t).div_const 2)) (fun t => sub_nonneg.mpr (hi t).le)
    intro x
    have hl := hmono (show -(2*|x|) ≤ 0 by exact neg_nonpos.mpr (by positivity))
    have hu := hmono (show 0 ≤ 2*|x| by positivity)
    dsimp at hl hu
    obtain ⟨t,_,he⟩ := intermediate_value_Icc (show -(2*|x|) ≤ 2*|x| by linarith [abs_nonneg x])
      hf.continuousOn (show x ∈ Icc (f (-(2*|x|))) (f (2*|x|)) from
        ⟨by linarith [neg_abs_le x],by linarith [le_abs_self x]⟩)
    exact ⟨t,he⟩
  let T := hm.orderIsoOfSurjective _ sur
  refine ⟨T,hf0,hd,fun u => ?_⟩
  have hd' : HasDerivAt T (v (T.symm u))⁻¹ (T.symm u) := hd _
  rw [← inv_inv (v _)]
  exact hd'.of_local_left_inverse T.symm.continuous.continuousAt
    (inv_ne_zero (hp _).ne') (.of_forall T.apply_symm_apply)

variable {v : ℝ → ℝ} {T : ℝ ≃o ℝ} (h : Clock v T)
include h

theorem Clock.symm_zero : T.symm 0 = 0 := T.symm_apply_eq.mpr h.zero.symm

theorem Clock.pos {t : ℝ} (ht : 0 < t) : 0 < T t := h.zero ▸ T.strictMono ht

theorem Clock.symm_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ T.symm t :=
  h.symm_zero ▸ T.symm.monotone ht

theorem Clock.shift {P : ℝ} (hv : Function.Periodic v P) (u : ℝ) :
    T.symm (u + T P) = T.symm u + P := by
  let f (t : ℝ) := T (t+P)-T t
  have hd (t) : HasDerivAt f 0 t := by
    refine (((h.deriv (t+P)).comp_add_const t P).sub (h.deriv t)).congr_deriv ?_
    rw [hv,sub_self]
  have he := is_const_of_deriv_eq_zero (f := f) (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) (T.symm u) 0
  unfold f at he
  rw [h.zero,zero_add,T.apply_symm_apply] at he
  apply T.injective
  rw [T.apply_symm_apply]
  linarith

end CQL.Cycling.Hopf
