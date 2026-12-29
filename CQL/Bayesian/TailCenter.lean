module

public import CQL.Bayesian.Dirichlet
import Mathlib.Tactic.Linarith

/-!
# Centers on closed faces

The center may put its entire mass on the first coordinate, even
though the law itself is drawn in the relative interior. In that case
any tail center suffices.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Thickness
variable {Y : Type*} {s : Finset Y} {i : Y} {q : Y → ℝ}

def Center (s : Finset Y) (q : Y → ℝ) : Prop :=
  (∀ j ∈ s, 0 ≤ q j) ∧ massOn q s = 1

theorem Center.le (h : Center s q) (hi : i ∈ s) : q i ≤ 1 :=
  (Finset.single_le_sum h.1 hi).trans h.2.le

theorem Center.split [DecidableEq Y] (hi : i ∉ s) (hs : s.Nonempty)
    (h : Center (insert i s) q) :
    ∃ z, Center s z ∧ ∀ j ∈ s, (1-q i) * z j = q j := by
  have hb : ∀ j ∈ s, 0 ≤ q j := fun j hj => h.1 j (Finset.mem_insert_of_mem hj)
  have he : massOn q s = 1 - q i := by
    have hh := h.2
    rw [mass_insert _ hi] at hh
    linarith
  rcases (h.le (Finset.mem_insert_self _ _)).eq_or_lt with hq | hq
  · obtain ⟨k,hk⟩ := hs
    refine ⟨fun j => if j = k then 1 else 0, ⟨fun j _ => ?_,?_⟩,?_⟩
    · dsimp only
      split <;> simp
    · simp [massOn,hk]
    · intro j hj
      have hh : q j ≤ massOn q s := Finset.single_le_sum hb hj
      rw [hq,sub_self,zero_mul]
      exact le_antisymm (hb j hj) (by linarith)
  · have hp := sub_pos.mpr hq
    refine ⟨fun j => q j / (1 - q i), ⟨fun j hj => div_nonneg (hb j hj) hp.le,?_⟩,?_⟩
    · rw [massOn,← Finset.sum_div]
      exact (div_eq_iff hp.ne').mpr (he.trans (one_mul _).symm)
    · intro j _
      exact mul_div_cancel₀ _ hp.ne'

end CQL.Bayesian.Thickness
