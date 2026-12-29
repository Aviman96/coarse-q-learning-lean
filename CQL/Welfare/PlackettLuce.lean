module

public import CQL.Welfare.SingletonShifts
public import Mathlib.Data.List.Permutation
import Mathlib.Data.Fin.Rev
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite Plackett–Luce rankings

Appendix F, proof of Proposition F.1, PDF pp. 96–97. Draw one complete
ranking from best to worst, choosing among the remaining classes in
proportion to their positive weights. Its top choice in every nonempty
menu has the weight-proportional distribution, simultaneously.
-/

@[expose] public section

noncomputable section

namespace CQL

variable {S : Type*} [DecidableEq S]

private def orders (U : Finset S) := U.toList.permutations.toFinset

private theorem mem_orders {U : Finset S} {l : List S} :
    l ∈ orders U ↔ l.Nodup ∧ l.toFinset = U := by
  simp only [orders, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr U.nodup_toList, (List.toFinset_eq_of_perm _ _ h).trans (by simp)⟩
  · rintro ⟨hn, hu⟩
    exact List.perm_of_nodup_nodup_toFinset_eq hn U.nodup_toList (hu.trans (by simp))

private theorem cons_mem_orders {U : Finset S} {x : S} {l : List S} :
    x :: l ∈ orders U ↔ x ∈ U ∧ l ∈ orders (U.erase x) := by
  simp only [mem_orders, List.nodup_cons, List.toFinset_cons]
  constructor
  · rintro ⟨⟨hx, hn⟩, rfl⟩
    exact ⟨Finset.mem_insert_self _ _, hn, (Finset.erase_insert (by simpa using hx)).symm⟩
  · rintro ⟨hx, hn, hl⟩
    refine ⟨⟨?_, hn⟩, ?_⟩
    · intro h
      exact Finset.notMem_erase x U (hl ▸ List.mem_toFinset.mpr h)
    · rw [hl, Finset.insert_erase hx]

private theorem sum_orders_cons (U : Finset S) (hU : U.Nonempty) (F : List S → ℝ) :
    ∑ l ∈ orders U, F l = ∑ x ∈ U, ∑ l ∈ orders (U.erase x), F (x :: l) := by
  let tails (x : S) := (orders (U.erase x)).image (List.cons x)
  have heq : orders U = U.biUnion tails := by
    ext l
    cases l with
    | nil => simp [mem_orders, tails, Ne.symm hU.ne_empty]
    | cons x l => simp [tails, cons_mem_orders]
  have hd : (↑U : Set S).PairwiseDisjoint tails := by
    intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    rintro _ hx hy
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k, _, he⟩ := Finset.mem_image.mp hy
    exact hxy (List.cons.inj he).1.symm
  rw [heq, Finset.sum_biUnion hd]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_image fun _ _ _ _ he => (List.cons.inj he).2

/-- The probability of a specified best-to-worst list: multiply the conditional draw
probabilities as the set of remaining classes shrinks. -/
def plListWeight (w : S → ℝ) : List S → ℝ
  | [] => 1
  | x :: l => (w x / ∑ t ∈ (x :: l).toFinset, w t) * plListWeight w l

private theorem plListWeight_eq_prod (w : S → ℝ) {l : List S} (hl : l.Nodup) :
    plListWeight w l = ∏ x ∈ l.toFinset, w x / ∑ y ∈ l.toFinset.filter (l.idxOf x ≤ l.idxOf ·), w y := by
  classical
  induction l with
  | nil => simp [plListWeight]
  | cons a l ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hl
    rw [plListWeight, List.toFinset_cons, Finset.prod_insert (by simpa using ha), ih hn]
    congr 1
    · simp
    · apply Finset.prod_congr rfl
      intro x hx
      have hax : a ≠ x := fun h => ha (h ▸ List.mem_toFinset.mp hx)
      have hf : (insert a l.toFinset).filter (fun y => (a :: l).idxOf x ≤ (a :: l).idxOf y) =
          l.toFinset.filter (fun y => l.idxOf x ≤ l.idxOf y) := by
        ext y
        by_cases h : a = y
        · subst y
          simp [List.idxOf_cons_ne _ hax, ha]
        · simp [List.idxOf_cons_ne _ hax, List.idxOf_cons_ne _ h, Ne.symm h]
      rw [hf]

private theorem plListWeight_cons {w : S → ℝ} {U : Finset S} {x : S} (hx : x ∈ U)
    {l : List S} (hl : l ∈ orders (U.erase x)) :
    plListWeight w (x :: l) = (w x / ∑ t ∈ U, w t) * plListWeight w l := by
  rw [plListWeight, (mem_orders.mp (cons_mem_orders.mpr ⟨hx, hl⟩)).2]

private theorem plListWeight_pos (w : S → ℝ) (hw : ∀ s, 0 < w s) (l : List S) :
    0 < plListWeight w l := by
  induction l with
  | nil => exact zero_lt_one
  | cons x l ih =>
    exact mul_pos (div_pos (hw x) (Finset.sum_pos (fun t _ => hw t) ⟨x, by simp⟩)) ih

private theorem sum_plListWeight (w : S → ℝ) (hw : ∀ s, 0 < w s) (U : Finset S) :
    ∑ l ∈ orders U, plListWeight w l = 1 := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hU
    · simp [orders, List.permutations, plListWeight]
    · rw [sum_orders_cons U hU]
      calc
        _ = ∑ x ∈ U, w x / (∑ t ∈ U, w t) := by
          apply Finset.sum_congr rfl
          intro x hx
          simp_rw [Finset.sum_congr rfl (fun l hl => plListWeight_cons (w := w) hx hl),
            ← Finset.mul_sum, ih _ (Finset.erase_ssubset hx), mul_one]
        _ = 1 := by rw [← Finset.sum_div, div_self (Finset.sum_pos (fun t _ => hw t) hU).ne']

private def firstIndicator (M : Finset S) (s : S) (l : List S) : ℝ :=
  if s ∈ M ∧ ∀ t ∈ M, l.idxOf s ≤ l.idxOf t then 1 else 0

private theorem firstIndicator_cons (M : Finset S) {s : S} (hs : s ∈ M) (x : S) (l : List S) :
    firstIndicator M s (x :: l) =
      if x ∈ M then (if s = x then 1 else 0) else firstIndicator M s l := by
  by_cases hx : x ∈ M
  · rw [ite_eq_left hx]
    by_cases he : s = x
    · subst s
      simp [firstIndicator, hx]
    · have hnot : ¬ ∀ t ∈ M, (x :: l).idxOf s ≤ (x :: l).idxOf t := by
        intro h
        simpa [List.idxOf_cons_ne _ (Ne.symm he)] using h x hx
      simp [firstIndicator, hs, hnot, he]
  · have hne (t : S) (ht : t ∈ M) : x ≠ t := fun h => hx (h ▸ ht)
    rw [ite_eq_right hx]
    simp only [firstIndicator, hs, true_and, List.idxOf_cons_ne _ (hne s hs)]
    congr 1
    exact propext (forall_congr' fun t => forall_congr' fun ht => by simp [List.idxOf_cons_ne _ (hne t ht)])

private theorem sum_draw_marginal (w : S → ℝ) (hw : ∀ s, 0 < w s)
    {U M : Finset S} (hMU : M ⊆ U) {s : S} (hs : s ∈ M) :
    ∑ x ∈ U, w x / (∑ t ∈ U, w t) * (if x ∈ M then (if s = x then 1 else 0)
        else w s / (∑ t ∈ M, w t)) = w s / (∑ t ∈ M, w t) := by
  let c := w s / ∑ t ∈ M, w t
  have hM : (∑ t ∈ M, w t) ≠ 0 := (Finset.sum_pos (fun t _ => hw t) ⟨s, hs⟩).ne'
  have hU : (∑ t ∈ U, w t) ≠ 0 := (Finset.sum_pos (fun t _ => hw t) ⟨s, hMU hs⟩).ne'
  rw [← Finset.sum_sdiff hMU (f := fun x => _)]
  calc
    _ = (∑ x ∈ U \ M, w x) / (∑ t ∈ U, w t) * c + w s / (∑ t ∈ U, w t) := by
      congr 1
      · rw [Finset.sum_div, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x hx
        rw [ite_eq_right (Finset.mem_sdiff.mp hx).2]
      · rw [Finset.sum_eq_single s]
        · simp [hs]
        · intro x hx hne
          simp [hx, Ne.symm hne]
        · exact fun h => (h hs).elim
    _ = _ := by
      dsimp [c]
      have hsum := Finset.sum_sdiff hMU (f := w)
      field_simp [hU, hM]
      linear_combination w s * hsum

private theorem plList_marginal (w : S → ℝ) (hw : ∀ s, 0 < w s) (U : Finset S) :
    ∀ M ⊆ U, ∀ s ∈ M, ∑ l ∈ orders U, plListWeight w l * firstIndicator M s l =
      w s / (∑ t ∈ M, w t) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro M hMU s hs
    rw [sum_orders_cons U ⟨s, hMU hs⟩]
    apply Eq.trans _ (sum_draw_marginal w hw hMU hs)
    apply Finset.sum_congr rfl
    intro x hx
    calc
      _ = (w x / ∑ t ∈ U, w t) * ∑ l ∈ orders (U.erase x), plListWeight w l *
          (if x ∈ M then (if s = x then 1 else 0) else firstIndicator M s l) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l hl
        rw [plListWeight_cons hx hl, firstIndicator_cons M hs, mul_assoc]
      _ = _ := by
        by_cases h : x ∈ M
        · simp only [ite_eq_left h, ← Finset.sum_mul, sum_plListWeight w hw, one_mul]
        · have hsub : M ⊆ U.erase x := fun t ht => Finset.mem_erase.mpr
            ⟨fun e => h (e ▸ ht), hMU ht⟩
          simp only [ite_eq_right h, ih _ (Finset.erase_ssubset hx) M hsub s hs]

variable [Fintype S]

/-- Read a total ranking from best to worst (largest canonical rank first). -/
def rankingList (r : ClassRanking S) : List S := List.ofFn fun i => r.symm i.rev

private theorem rankingList_mem (r : ClassRanking S) : rankingList r ∈ orders Finset.univ := by
  apply mem_orders.mpr
  refine ⟨List.nodup_ofFn_ofInjective (r.symm.injective.comp Fin.rev_injective), ?_⟩
  apply Finset.eq_univ_of_forall
  intro x
  apply List.mem_toFinset.mpr
  exact List.mem_ofFn.mpr ⟨(r x).rev, by simp⟩

private theorem sum_rankings (F : List S → ℝ) :
    ∑ r : ClassRanking S, F (rankingList r) = ∑ l ∈ orders Finset.univ, F l := by
  classical
  apply Finset.sum_bij (fun r _ => rankingList r) (fun r _ => rankingList_mem r) _ _ (fun _ _ => rfl)
  · intro r _ q _ he
    apply Equiv.symm_bijective.injective
    ext j
    simpa using congrFun (List.ofFn_injective he) j.rev
  · intro l hl
    obtain ⟨hn, hu⟩ := mem_orders.mp hl
    have hall (x : S) : x ∈ l := List.mem_toFinset.mp (hu ▸ Finset.mem_univ x)
    have he : l.length = Fintype.card S := by rw [← List.toFinset_card_of_nodup hn, hu, Finset.card_univ]
    let r : ClassRanking S := (((hn.getEquivOfForallMemList l hall).symm).trans
      (finCongr he)).trans Fin.revPerm
    refine ⟨r, Finset.mem_univ _, List.ext_getElem (by simp [rankingList, he]) ?_⟩
    intro i hi hi'
    simp [rankingList, r, List.getElem_ofFn]

private theorem idxOf_rankingList (r : ClassRanking S) (s : S) :
    (rankingList r).idxOf s = ((r s).rev : ℕ) := by
  have hn := (mem_orders.mp (rankingList_mem r)).1
  have hi : ((r s).rev : ℕ) < (rankingList r).length := by simpa [rankingList] using (r s).rev.isLt
  have he : (rankingList r)[(r s).rev.val] = s := by
    simp only [rankingList, List.getElem_ofFn]
    change r.symm (r s).rev.rev = s
    simp
  have h := hn.idxOf_getElem _ hi
  rw [he] at h
  exact h

private theorem firstIndicator_rankingList (H : MenuSupport S) (r : ClassRanking S)
    (ω : Menu H) (s : S) : firstIndicator ω.val s (rankingList r) =
      (pureProfile (rankingSelector H r)).val ω s := by
  simp only [firstIndicator, pureProfile_apply, idxOf_rankingList, ← Fin.le_def, Fin.rev_le_rev]
  congr 1
  apply propext
  constructor
  · rintro ⟨hs, h⟩
    exact r.injective (le_antisymm (rankingSelector_max H r ω s hs) (h _ (rankingSelector H r ω).property))
  · rintro rfl
    exact ⟨(rankingSelector H r ω).property, rankingSelector_max H r ω⟩

/-- Probability of the complete strict ranking under sampling without replacement in
proportion to the remaining weights. -/
def plackettLuceWeight (w : S → ℝ) (r : ClassRanking S) : ℝ := plListWeight w (rankingList r)

/-- The usual Plackett–Luce product indexed by rank. At stage `j` exactly the classes
whose ranks are at most `j` remain available. -/
theorem plackettLuceWeight_eq_prod (w : S → ℝ) (r : ClassRanking S) :
    plackettLuceWeight w r = ∏ j : Fin (Fintype.card S),
      w (r.symm j) / ∑ t ∈ Finset.univ.filter (r · ≤ j), w t := by
  classical
  obtain ⟨hn, hu⟩ := mem_orders.mp (rankingList_mem r)
  rw [plackettLuceWeight, plListWeight_eq_prod w hn, hu]
  simp only [idxOf_rankingList, ← Fin.le_def, Fin.rev_le_rev]
  simpa only [Equiv.apply_symm_apply] using
    (r.symm.prod_comp (fun x => w x / ∑ t ∈ Finset.univ.filter (r · ≤ r x), w t)).symm

theorem plackettLuceWeight_pos (w : S → ℝ) (hw : ∀ s, 0 < w s) (r : ClassRanking S) :
    0 < plackettLuceWeight w r := plListWeight_pos w hw _

theorem sum_plackettLuceWeight (w : S → ℝ) (hw : ∀ s, 0 < w s) :
    ∑ r : ClassRanking S, plackettLuceWeight w r = 1 :=
  (sum_rankings (plListWeight w)).trans (sum_plListWeight w hw Finset.univ)

/-- A single distribution on full rankings gives the weight-proportional marginals on
all supported menus, with zero probability outside each menu. -/
theorem plackettLuce_marginal (H : MenuSupport S) (w : S → ℝ) (hw : ∀ s, 0 < w s)
    (ω : Menu H) (s : S) :
    ∑ r, plackettLuceWeight w r * (pureProfile (rankingSelector H r)).val ω s =
      if s ∈ ω.val then w s / (∑ t ∈ ω.val, w t) else 0 := by
  simp_rw [← firstIndicator_rankingList, plackettLuceWeight]
  rw [sum_rankings (fun l => plListWeight w l * firstIndicator ω.val s l)]
  by_cases hs : s ∈ ω.val
  · exact (plList_marginal w hw _ _ (Finset.subset_univ _) _ hs).trans (ite_eq_left hs).symm
  · simp [firstIndicator, hs]

end CQL
