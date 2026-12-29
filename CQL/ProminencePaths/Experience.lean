module

public import CQL.Core.Recursion
public import CQL.Equilibrium.LogitOdds
import Mathlib.Tactic.Ring

/-!
# Response to a single experience

Conditional comparison at the same pre-update record. Different histories
with the same valuations and the same visit count of the chosen class
are sufficient. The next menu can be unrelated to the preceding one.
-/

@[expose] public section
noncomputable section

namespace CQL.Experience
variable {S : Type*} [DecidableEq S] {s : S}

/-- Finite rewards and no normalization of the initial observation weights. -/
theorem step (κ : Prior S) {a b : ℕ → S} {k l : ℕ} {u v : Valuation S} {r q : ℕ → ℝ}
    (ha : a k = s) (hb : b l = s) (hn : visitsBefore a k s = visitsBefore b l s)
    (hv : learningValuation κ u a r k = learningValuation κ v b q l) (hr : r k < q l) :
    let x := learningValuation κ u a r (k+1)
    let y := learningValuation κ v b q (l+1)
    y s - x s = (q l - r k) / (κ.val s + visitsBefore a k s + 1) ∧
    x s < y s ∧ ∀ t, t ≠ s → x t = y t := by
  dsimp only
  have he : learningValuation κ v b q (l+1) s - learningValuation κ u a r (k+1) s =
      (q l - r k) / (κ.val s + visitsBefore a k s + 1) := by
    simp only [learningValuation,hv,visitIndicator,ha,hb,ite_true,gain,hn]
    ring
  refine ⟨he,sub_pos.mp ?_,?_⟩
  · rw [he]
    exact div_pos (sub_pos.mpr hr) (add_pos (add_pos_of_pos_of_nonneg (κ.property s)
      (Nat.cast_nonneg _)) one_pos)
  · intro t hts
    simp [learningValuation,hv,visitIndicator,ha,hb,hts.symm]

variable [Fintype S]

/-- Supply a support containing the test row even if it is a counterfactual
menu for the stationary policy. Full coverage is needed only for the API. -/
private def rows (m : Finset S) (hs : s ∈ m) : MenuSupport S where
  menus := {m,Finset.univ}
  support_ne := ⟨m,by simp⟩
  menu_ne ω h := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact ⟨s,hs⟩
    · exact ⟨s,Finset.mem_univ _⟩
  covers i := ⟨Finset.univ,by simp,Finset.mem_univ i⟩

theorem response (β : Sensitivity) {x y : Valuation S} (h : x s < y s)
    (hr : ∀ i, i ≠ s → x i = y i) (m : Finset S) :
    logit β x m s ≤ logit β y m s ∧
    (logit β x m s < logit β y m s ↔ 0 < β ∧ s ∈ m ∧ ∃ t ∈ m, t ≠ s) := by
  by_cases hs : s ∈ m
  · let H := rows m hs
    let ω : Menu H := ⟨m,by change m ∈ ({m,Finset.univ} : Finset (Finset S)); simp⟩
    refine ⟨(Odds.logit_conditions H β).2.2.2.2 x y ω s hs hr h.le,?_,?_⟩
    · intro hlt
      refine ⟨pos_of_ne_zero ?_, hs, ?_⟩
      · intro he
        simp [he] at hlt
      · by_contra! hnone
        have hm : m = {s} := Finset.ext fun i => by
          rw [Finset.mem_singleton]
          exact ⟨hnone i,fun e => e.symm ▸ hs⟩
        simp [hm] at hlt
    · rintro ⟨hb,_,ht⟩
      exact Odds.logit_own_strict hb x y ω hs ht hr h
  · simp [hs]

end CQL.Experience
