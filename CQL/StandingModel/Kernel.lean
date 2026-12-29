module

public import CQL.Core.ObjectiveMenu
public import CQL.Core.Logit
import Mathlib.GroupTheory.Perm.Basic

/-! # Label independence within the chosen class -/

@[expose] public section
noncomputable section
namespace CQL.StandingModel

open Set Filter
open scoped Topology

variable {A S : Type*} [DecidableEq A] [DecidableEq S] {ρ : A → S}

def LabelIndependent (K : WithinClassKernel ρ) : Prop :=
  ∀ (ψ : PhysicalMenu A) (s : S) (e : Equiv.Perm ↥(representatives ρ ψ s))
    (a : ↥(representatives ρ ψ s)), K.weight ψ s (e a).val = K.weight ψ s a.val

theorem label_independence (K : WithinClassKernel ρ) :
    LabelIndependent K ↔ K = uniformKernel ρ := by
  constructor
  · intro h
    have he : K.weight = (uniformKernel ρ).weight := by
      funext ψ s a
      rw [uniformKernel_weight]
      split_ifs with ha
      · let r := representatives ρ ψ s
        have hn : r.Nonempty := ⟨a,ha⟩
        have hw := K.sum_one ψ s ((representatives_nonempty_iff ρ ψ s).mp hn)
        have hc (b : A) (hb : b ∈ r) : K.weight ψ s b = K.weight ψ s a := by
          let i : ↥r := ⟨a,ha⟩
          let j : ↥r := ⟨b,hb⟩
          have hh := h ψ s (Equiv.swap i j) i
          rw [Equiv.swap_apply_left] at hh
          exact hh
        rw [Finset.sum_congr rfl hc,Finset.sum_const,nsmul_eq_mul] at hw
        exact (eq_div_iff (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hn))).mpr
          ((mul_comm ..).trans hw)
      · exact K.zero_of_notMem _ _ _ ha
    cases K
    unfold uniformKernel at he ⊢
    congr
  · rintro rfl ψ s e a
    simp [(e a).property,a.property]

def chosen (K : WithinClassKernel ρ) (β : Sensitivity) (v : Valuation S)
    (ψ : PhysicalMenu A) (a : A) : ℝ :=
  logit β v (ψ.val.image ρ) (ρ a) * K.weight ψ (ρ a) a

theorem class_total (K : WithinClassKernel ρ) (β : Sensitivity) (v : Valuation S)
    (ψ : PhysicalMenu A) (s : S) :
    ∑ a ∈ representatives ρ ψ s, chosen K β v ψ a =
      logit β v (ψ.val.image ρ) s := by
  have hw (a : A) (ha : a ∈ representatives ρ ψ s) :
      chosen K β v ψ a = logit β v (ψ.val.image ρ) s * K.weight ψ s a := by
    rw [chosen,(Finset.mem_filter.mp ha).2]
  rw [Finset.sum_congr rfl hw,← Finset.mul_sum]
  by_cases hs : s ∈ ψ.val.image ρ
  · rw [K.sum_one ψ s hs,mul_one]
  rw [logit_of_notMem _ _ hs,zero_mul]

theorem uniform_choice (ρ : A → S) (β : Sensitivity) (v : Valuation S)
    {ψ : PhysicalMenu A} {a : A} (ha : a ∈ ψ.val) :
    chosen (uniformKernel ρ) β v ψ a =
      logit β v (ψ.val.image ρ) (ρ a) / (representatives ρ ψ (ρ a)).card := by
  have hr : a ∈ representatives ρ ψ (ρ a) := Finset.mem_filter.mpr ⟨ha,rfl⟩
  rw [chosen,uniformKernel_weight,ite_eq_left hr,← mul_div_assoc,mul_one]

end CQL.StandingModel
