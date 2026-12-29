module

public import CQL.Bayesian.RewardUpdate
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
# Realizing arbitrary initial values without changing observed rewards

The two new labels carry values strictly bracketing the given finite
families. The original objective outcomes retain all their probabilities.
Both added outcomes have zero objective probability.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian
open Set Filter Topology
variable {S Y : Type*}

def pad (l u : ℝ) (v : Y → ℝ) : Option (Option Y) → ℝ
  | none => l
  | some none => u
  | some (some j) => v j

variable [Fintype Y]

def Law.pad (q : Law Y) : Law (Option (Option Y)) where
  mass := Bayesian.pad 0 0 q.mass
  nonneg := by
    rintro (_|(_|j))
    · exact le_rfl
    · exact le_rfl
    · exact q.nonneg j
  total := by simp [Fintype.sum_option,Bayesian.pad,q.total]

theorem Law.pad_preserves (q : Law Y) (v : Y → ℝ) (l u : ℝ) (f : ℝ → ℝ) :
    ∑ j, q.pad.mass j * f (Bayesian.pad l u v j) = ∑ j, q.mass j * f (v j) := by
  simp [Law.pad,Bayesian.pad,Fintype.sum_option]

theorem bracket_shapes (v : Y → ℝ) {l u x k : ℝ} (hl : l < x) (hu : x < u) (hk : 0 < k) :
    ∃ a : Option (Option Y) → ℝ, (∀ j, 0 < a j) ∧ (∑ j, a j) = k ∧
      (∑ j, pad l u v j * a j) = k*x := by
  let m := (Fintype.card Y : ℝ)
  let r := ∑ j, v j
  let t (d : ℝ) := k - m*d
  let s (d : ℝ) := k*x - r*d
  have h₀ : ∀ᶠ d in 𝓝 (0 : ℝ), l * t d < s d := by
    have hc : IsOpen {d | l * t d < s d} :=
      isOpen_lt (by unfold t; fun_prop) (by unfold s; fun_prop)
    exact hc.mem_nhds (show l * t 0 < s 0 by
      simpa [t,s,mul_comm] using mul_lt_mul_of_pos_left hl hk)
  have h₁ : ∀ᶠ d in 𝓝 (0 : ℝ), s d < u * t d := by
    have hc : IsOpen {d | s d < u * t d} :=
      isOpen_lt (by unfold s; fun_prop) (by unfold t; fun_prop)
    exact hc.mem_nhds (show s 0 < u * t 0 by
      simpa [t,s,mul_comm] using mul_lt_mul_of_pos_left hu hk)
  have he : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d ∧ l * t d < s d ∧ s d < u * t d :=
    Eventually.and (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin)
      ((h₀.and h₁).filter_mono nhdsWithin_le_nhds)
  obtain ⟨d,hd,h₀',h₁'⟩ := he.exists
  let a := (u * t d - s d)/(u-l)
  let b := (s d - l * t d)/(u-l)
  have h := sub_pos.mpr (hl.trans hu)
  have hab : a + b = t d := by unfold a b; field_simp; ring
  have hv : l*a + u*b = s d := by unfold a b; field_simp; ring
  refine ⟨pad a b (fun _ : Y => d),?_,?_,?_⟩
  · rintro (_|(_|j))
    · exact div_pos (sub_pos.mpr h₁') h
    · exact div_pos (sub_pos.mpr h₀') h
    · exact hd
  · simp only [Fintype.sum_option,pad,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change a + (b + m*d) = k
    rw [← add_assoc,hab]
    exact sub_add_cancel _ _
  · simp only [Fintype.sum_option,pad,← Finset.sum_mul]
    change l*a + (u*b + r*d) = k*x
    rw [← add_assoc,hv]
    exact sub_add_cancel _ _

theorem initial_values [Fintype S] (v : Y → ℝ) (x k : S → ℝ) (hk : ∀ i, 0 < k i) :
    ∃ l u : ℝ, (∀ j, l < v j ∧ v j < u) ∧ (∀ i, l < x i ∧ x i < u) ∧
      ∃ a : S → Option (Option Y) → ℝ, PositiveShapes a ∧
        ∀ i, shapeMass a i = k i ∧ prediction (pad l u v) a i = x i := by
  have hf := (Set.finite_range v).union (Set.finite_range x)
  obtain ⟨l,hl⟩ := hf.bddBelow
  obtain ⟨u,hu⟩ := hf.bddAbove
  have h (z : ℝ) (hz : z ∈ range v ∪ range x) : l-1 < z ∧ z < u+1 :=
    ⟨by linarith [hl hz], by linarith [hu hz]⟩
  have hx (i : S) := h (x i) (Or.inr (mem_range_self i))
  choose a ha hm hv using fun i => bracket_shapes v (hx i).1 (hx i).2 (hk i)
  refine ⟨l-1,u+1,fun j => h _ (Or.inl (mem_range_self j)),hx,a,ha,fun i => ⟨hm i,?_⟩⟩
  rw [prediction,show shapeMass a i = k i from hm i,
    show weighted (pad (l-1) (u+1) v) a i = k i*x i from hv i]
  exact mul_div_cancel_left₀ _ (hk i).ne'

end CQL.Bayesian
