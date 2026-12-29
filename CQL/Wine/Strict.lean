module

public import CQL.Wine.Table
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The two strict valuation equilibria

December 24, lines 599, 739 and 3918–3920. Use menu-wise strictness
and the actual balance equations for both singleton-supported labels.
-/

@[expose] public section
noncomputable section
namespace CQL.Wine

def prefer (i : Label) : Selector support := fun ω =>
  ⟨if i ∈ ω.val then i else if 0 ∈ ω.val then 0 else 1, by revert ω i; decide⟩

theorem prefer_pair (i : Label) : (prefer i pair).val = i := by
  fin_cases i <;> rfl

theorem prefer_strict {v : Valuation Label} {i : Label}
    (h : ∀ j, j ≠ i → v j < v i) : IsStrictSelector support v (prefer i) := by
  intro ω r hr hn
  rcases rows ω with rfl | rfl | rfl
  · rw [prefer_pair] at hn ⊢
    exact h r hn
  · exact (hn ((Finset.mem_singleton.mp hr).trans
      (Finset.mem_singleton.mp (prefer i soloB).property).symm)).elim
  · exact (hn ((Finset.mem_singleton.mp hr).trans
      (Finset.mem_singleton.mp (prefer i soloC).property).symm)).elim

theorem prefer_B : IsStrictSelector support ![1, 0] (prefer 0) := by
  apply prefer_strict
  intro j hj
  fin_cases j <;> norm_num at *

theorem prefer_C : IsStrictSelector support ![0, 1/2] (prefer 1) := by
  apply prefer_strict
  intro j hj
  fin_cases j <;> norm_num at *

theorem strict_bordeaux :
    IsVE (tree 0) ![1, 0] (pureProfile (H := support) (prefer 0)) ∧ MenuWiseStrict support ![1, 0] := by
  refine ⟨⟨(prefer_B.greedy_iff _).2 rfl, fun i => ?_⟩,
    (menuWiseStrict_iff_exists_strictSelector _ _).2 ⟨_,prefer_B⟩⟩
  obtain ⟨hm, hr⟩ := profile_masses 0 (pureProfile (H := support) (prefer 0))
  rw [hm, hr]
  fin_cases i <;> norm_num [prefer_pair]

theorem strict_chianti :
    IsVE (tree 0) ![0, 1/2] (pureProfile (H := support) (prefer 1)) ∧ MenuWiseStrict support ![0, 1/2] := by
  refine ⟨⟨(prefer_C.greedy_iff _).2 rfl, fun i => ?_⟩,
    (menuWiseStrict_iff_exists_strictSelector _ _).2 ⟨_,prefer_C⟩⟩
  obtain ⟨hm, hr⟩ := profile_masses 0 (pureProfile (H := support) (prefer 1))
  rw [hm, hr]
  fin_cases i <;> norm_num [prefer_pair]

theorem low_strict_iff (v : Valuation Label) :
    v ∈ veSet (tree 0) ∧ MenuWiseStrict support v ↔ v = ![1, 0] ∨ v = ![0, 1/2] := by
  constructor
  · rintro ⟨⟨p,hp⟩,hs⟩
    obtain ⟨a,ha⟩ := (menuWiseStrict_iff_exists_strictSelector _ _).1 hs
    have e := (ha.greedy_iff p).1 hp.1
    have hq : p.val pair 0 = 1 ∨ p.val pair 0 = 0 := by
      rw [e, pureProfile_apply]
      split <;> simp
    have hb := hp.2 0
    have hc := hp.2 1
    obtain ⟨hm,hr⟩ := profile_masses 0 p
    rw [hm,hr] at hb hc
    rcases hq with h | h
    · left
      funext i
      fin_cases i <;> norm_num [h] at hb hc ⊢ <;> linarith
    · right
      funext i
      fin_cases i <;> norm_num [h] at hb hc ⊢ <;> linarith
  · rintro (rfl | rfl)
    · exact ⟨⟨_,strict_bordeaux.1⟩,strict_bordeaux.2⟩
    · exact ⟨⟨_,strict_chianti.1⟩,strict_chianti.2⟩

end CQL.Wine
