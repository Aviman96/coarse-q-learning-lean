module

public import CQL.Core.Dynamics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced binary constant-sum trees

December 24, Appendix I, physical p. 148, lines 9412–9429. The original
tree and its payoffs remain in their physical units, with common midpoint
`c`. Rows of the centered reward matrix include all classes.
-/

@[expose] public section
noncomputable section
namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Every supported menu is a pair and the sum of its two means is fixed. -/
structure BinaryConstantSum (T : ReducedTree S) (c : ℝ) : Prop where
  binary : ∀ ω : Menu T.support, ω.val.card = 2
  total : ∀ s r, {s,r} ∈ T.support.menus → payoff0 T {s,r} s + payoff0 T {s,r} r = 2*c

/-- The probability-weighted centered payoff from the edge `{s,r}`. -/
def BinaryConstantSum.B (T : ReducedTree S) (c : ℝ) (s r : S) : ℝ :=
  mass0 T {s,r} * (payoff0 T {s,r} s - c)

/-- The row-sum hypothesis of Proposition I.1. -/
structure Balanced (T : ReducedTree S) (c : ℝ) : Prop extends BinaryConstantSum T c where
  row : ∀ s, ∑ r, BinaryConstantSum.B T c s r = 0

variable {T : ReducedTree S} {c : ℝ}

namespace BinaryConstantSum

theorem no_singleton (h : BinaryConstantSum T c) (s : S) : {s} ∉ T.support.menus := by
  intro hs
  have hc := h.binary ⟨{s},hs⟩
  simp at hc

theorem distinct (h : BinaryConstantSum T c) {s r : S} (e : {s,r} ∈ T.support.menus) :
    s ≠ r := by
  rintro rfl
  simp [h.no_singleton] at e

theorem skew (h : BinaryConstantSum T c) (s r : S) : B T c r s = -B T c s r := by
  unfold B
  rw [Finset.pair_comm r s]
  by_cases hm : {s,r} ∈ T.support.menus
  · rw [show payoff0 T {s,r} r - c = -(payoff0 T {s,r} s - c) by linarith [h.total s r hm]]
    ring
  · simp [hm]

theorem sum_B (h : BinaryConstantSum T c) : ∑ s, ∑ r, B T c s r = 0 := by
  have he : ∑ s, ∑ r, B T c s r = -∑ s, ∑ r, B T c s r := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => h.skew r s
  linarith

/-- Reindex incident menus by their other endpoint. Unsupported pairs and
the diagonal carry zero mass, even when the center is nonzero. -/
theorem sum_pairs (h : BinaryConstantSum T c) (s : S) (f : Finset S → ℝ) :
    ∑ r, mass0 T {s,r} * f {s,r} =
      ∑ ω ∈ menusFor T.support s, T.parameters.mass ω * f ω.val := by
  let R := Finset.univ.filter fun r => {s,r} ∈ T.support.menus
  have memR (r : S) : r ∈ R ↔ {s,r} ∈ T.support.menus := by simp [R]
  rw [← Finset.sum_subset (s₁ := R) (Finset.subset_univ _) (f := fun r => mass0 T {s,r} * f {s,r})
    (fun r _ hr => by simp [mt (memR r).mpr hr])]
  refine Finset.sum_bij (fun r hr => (⟨{s,r}, (memR r).mp hr⟩ : Menu T.support))
    (fun r _ => mem_menusFor.mpr (by simp)) ?_ ?_ ?_
  · intro r hr u _ e
    have hu : r ∈ ({s,u} : Finset S) := by
      rw [← show ({s,r} : Finset S) = {s,u} from congrArg Subtype.val e]
      simp
    simpa [(h.distinct ((memR r).mp hr)).symm] using hu
  · intro ω hω
    obtain ⟨a,b,_,e⟩ := Finset.card_eq_two.mp (h.binary ω)
    have hs := mem_menusFor.mp hω
    rw [e, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact ⟨b, (memR b).mpr (e ▸ ω.property), Subtype.ext e.symm⟩
    · rw [Finset.pair_comm] at e
      exact ⟨a, (memR a).mpr (e ▸ ω.property), Subtype.ext e.symm⟩
  · intro r hr
    rw [mass0_of_mem T ((memR r).mp hr)]

theorem sum_pairMass (h : BinaryConstantSum T c) (s : S) :
    ∑ r, mass0 T {s,r} = availability T s := by
  simpa only [mul_one,availability] using h.sum_pairs s (fun _ => 1)

/-- Physical unconditional mean after subtracting the common midpoint
from each realized payoff when the class is chosen. -/
theorem centered_reward (h : BinaryConstantSum T c) (β : Sensitivity) (v : Valuation S) (s : S) :
    rewardMass T β v s - c * propensity T β v s =
      ∑ r, B T c s r * logit β v {s,r} s := by
  simp only [B, mul_assoc]
  rw [h.sum_pairs s (fun ω => (payoff0 T ω s - c) * logit β v ω s)]
  unfold rewardMass profileRewardMass propensity selectionMass logitProfile
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

/-- Conditional means and row sums at uniform menu-wise choice. -/
theorem uniform_row (h : BinaryConstantSum T c) (v : Valuation S) (s : S) :
    (assessment T 0 v s - c) * propensity T 0 v s = (∑ r, B T c s r) / 2 := by
  rw [sub_mul, assessment_mul_propensity, h.centered_reward, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hm : {s,r} ∈ T.support.menus
  · have hc : ({s,r} : Finset S).card = 2 := h.binary ⟨{s,r}, hm⟩
    simp [hc, div_eq_mul_inv]
  · simp [B,hm]

theorem uniform_ex_ante (h : BinaryConstantSum T c) (v : Valuation S) :
    ∑ s, rewardMass T 0 v s = c := by
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun s _ => h.uniform_row v s)
  simp_rw [sub_mul, assessment_mul_propensity] at he
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_propensity, mul_one, ← Finset.sum_div,
    h.sum_B, zero_div] at he
  exact sub_eq_zero.mp he

/-- Equality of conditional means at uniform choice identifies the common
value, even on disconnected supports. -/
theorem uniform_iff (h : BinaryConstantSum T c) (v : Valuation S) (a : ℝ) :
    assessment T 0 v = (fun _ => a) ↔ a = c ∧ Balanced T c := by
  constructor
  · intro he
    have ha := h.uniform_ex_ante v
    simp_rw [← assessment_mul_propensity, he] at ha
    rw [← Finset.mul_sum, sum_propensity, mul_one] at ha
    refine ⟨ha,h,fun s => ?_⟩
    have hr := h.uniform_row v s
    rw [he,ha,sub_self,zero_mul] at hr
    linarith
  · rintro ⟨rfl,hb⟩
    funext s
    have hr := h.uniform_row v s
    rw [hb.row, zero_div] at hr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right (propensity_pos T 0 v s).ne')

omit [Fintype S] in
theorem constant_logit (β : Sensitivity) (a : ℝ) (ω : Finset S) (s : S) :
    logit β (fun _ => a) ω s = logit 0 (fun _ => a) ω s := by
  have he := logit_add_const β (fun _ : S => 0) a ω s
  simpa [logit, logitDenom] using he

theorem propensity_eq (h : BinaryConstantSum T c) (β : Sensitivity) (a : ℝ) :
    propensity T β (fun _ => a) = fun s => availability T s / 2 := by
  funext s
  unfold propensity selectionMass logitProfile availability
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun ω hω => by
    simp [constant_logit β a ω.val s, logit_zero, mem_menusFor.mp hω, h.binary, div_eq_mul_inv]

end BinaryConstantSum

namespace Balanced

theorem zero_assessment (h : Balanced T c) (v : Valuation S) :
    assessment T 0 v = fun _ => c :=
  (h.toBinaryConstantSum.uniform_iff v c).mpr ⟨rfl,h⟩

theorem isSVE (h : Balanced T c) (β : Sensitivity) :
    IsSVE T β (fun _ => c) := by
  have he : logitProfile T.support β (fun _ => c) = logitProfile T.support 0 (fun _ => c) :=
    Subtype.ext (funext fun ω => funext fun s => BinaryConstantSum.constant_logit β c ω.val s)
  unfold IsSVE assessment rewardMass propensity
  rw [he]
  exact (h.zero_assessment _).symm

end Balanced
end CQL
