module

public import CQL.DistinctFolds.Separation
public import CQL.DistinctFolds.Counting
public import Mathlib.Data.Nat.Dist

/-!
# Multiplicity and the signed count change at every critical level

The singular solutions of the full system correspond bijectively
to one fixed local singular root and arbitrary regular roots on the
other components. Their number is the same multiplier that appears
in the jump. No root ordering or uniqueness on the regular components
is assumed.
-/

@[expose] public section
noncomputable section
namespace CQL.DistinctFolds
open Folds Critical Regularity Direct Set Filter
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
    {T : ReducedTree S} {β : Sensitivity} {j : Block T.support}

def singularFiber (T : ReducedTree S) (β : Sensitivity) :=
  {v | IsSVE T β v ∧ ¬ RegularAt T β v}

def repetitions (T : ReducedTree S) (β : Sensitivity) (j : Block T.support) :=
  ∏ i ∈ Finset.univ.erase j, (sveSet (tree T i) β).ncard

theorem repetitions_connected (hc : GraphConnected T.support)
    (β : Sensitivity) (j : Block T.support) : repetitions T β j = 1 := by
  have he : Finset.univ.erase j = ∅ := by
    ext i
    simp [connected_unique hc i j]
  rw [repetitions,he,Finset.prod_empty]

/-- All other solutions in the critical block are regular. -/
structure UniqueCritical (T : ReducedTree S) (β : Sensitivity) (j : Block T.support)
    (z : Valuation (Nodes j)) : Prop where
  root : IsSVE (tree T j) β z
  singular : ¬ RegularAt (tree T j) β z
  unique : ∀ w, IsSVE (tree T j) β w → ¬ RegularAt (tree T j) β w → w = z
  regular : ∀ i, i ≠ j → Regular (tree T i) β

variable {z : Valuation (Nodes j)}

theorem UniqueCritical.iff (h : UniqueCritical T β j z) (v : Valuation S) :
    v ∈ singularFiber T β ↔ IsSVE T β v ∧ restrict T.support v j = z := by
  refine ⟨fun hv => ⟨hv.1,?_⟩,?_⟩
  · have hs := hv.2
    rw [regularAt_iff,not_forall] at hs
    obtain ⟨i,hi⟩ := hs
    have hu := (isSVE_iff T β v).mp hv.1 i
    by_cases he : i = j
    · subst i
      exact h.unique _ hu hi
    exact (hi (h.regular i he _ hu)).elim
  rintro ⟨hv,he⟩
  refine ⟨hv,fun hr => h.singular ?_⟩
  rw [← he]
  exact (regularAt_iff T β v).mp hr j

def choices (T : ReducedTree S) (β : Sensitivity) (j i : Block T.support) :=
  {w | IsSVE (tree T i) β w ∧ (i = j → ¬ RegularAt (tree T i) β w)}

theorem UniqueCritical.choices_iff (h : UniqueCritical T β j z) (v : Valuation S) :
    v ∈ singularFiber T β ↔ ∀ i, restrict T.support v i ∈ choices T β j i := by
  rw [h.iff v,isSVE_iff]
  constructor
  · rintro ⟨hv,he⟩ i
    refine ⟨hv i,?_⟩
    rintro rfl
    rw [he]
    exact h.singular
  intro hv
  exact ⟨fun i => (hv i).1,h.unique _ (hv j).1 ((hv j).2 rfl)⟩

def UniqueCritical.equiv (h : UniqueCritical T β j z) :
    ↥(singularFiber T β) ≃ (∀ i, ↥(choices T β j i)) :=
  fiberEquiv _ _ h.choices_iff

theorem UniqueCritical.count (h : UniqueCritical T β j z) :
    (singularFiber T β).ncard = repetitions T β j := by
  have he : choices T β j j = {z} := by
    ext w
    exact ⟨fun hw => h.unique _ hw.1 (hw.2 rfl),
      fun hw => (show w = z from hw).symm ▸ ⟨h.root,fun _ => h.singular⟩⟩
  rw [fiber_card _ _ h.choices_iff,← Finset.mul_prod_erase _ _ (Finset.mem_univ j),he,
    ncard_singleton,one_mul]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' := (Finset.mem_erase.mp hi).1
  have e : choices T β j i = sveSet (tree T i) β := by
    ext w
    exact ⟨fun hw => hw.1,fun hw => ⟨hw,fun he => (hi' he).elim⟩⟩
  rw [e]

def Jump (T : ReducedTree S) (β : Sensitivity) (j : Block T.support)
    (z : Valuation (Nodes j)) : Prop :=
  let M := repetitions T β j
  let J := foldJacobian (equation (tree T j)) (z,(β:ℝ))
  Odd M ∧ 0 < M ∧
  ∃ left right : ℕ,
    (∀ᶠ γ in 𝓝[<] β, (sveSet T γ).ncard = left) ∧
    (∀ᶠ γ in 𝓝[>] β, (sveSet T γ).ncard = right) ∧
    left + right = 2 * (sveSet T β).ncard ∧ Nat.dist left right = 2*M ∧
    ((0 < J ∧ right = left + 2*M) ∨ (J < 0 ∧ left = right + 2*M))

theorem UniqueCritical.jump (h : UniqueCritical T β j z) (ht : AllTests T) :
    Jump T β j z := by
  have hj := (ht.components j).simple h.root h.singular
  have step := one_fold _ h.root h.singular hj
    (fun p hp hn => Classical.byContradiction fun hu => hn (h.unique p hp hu))
  have pos := (ncard_pos (finite_all_fibers (tree T j) β)).mpr ⟨z,h.root⟩
  have others (i) (hi : i ≠ j) := h.regular i hi
  obtain ⟨ho,hp,left,right,hl,hr,he,hd⟩ := multiplicity (β := β) j
    (foldJacobian (equation (tree T j)) (z,(β:ℝ)))
    (fun i γ => (sveSet (tree T i) γ).ncard) (fun γ => (sveSet T γ).ncard)
    (total_count T) pos hj (fun i hi => ⟨odd_count _ _ (others i hi),
      (locally_constant_count _ _ (others i hi)).2.mono fun _ hγ => hγ.2.2⟩) step
  refine ⟨ho,hp,left,right,hl,hr,he,?_,hd⟩
  rcases hd with ⟨_,h'⟩ | ⟨_,h'⟩
  · rw [Nat.dist_eq_sub_of_le (h'.symm ▸ Nat.le_add_right _ _),h',Nat.add_sub_cancel_left]
    rfl
  · rw [Nat.dist_eq_sub_of_le_right (h'.symm ▸ Nat.le_add_right _ _),h',Nat.add_sub_cancel_left]
    rfl

theorem AllTests.at_level (h : AllTests T) (hs : ¬ Regular T β) :
    0 < (β:ℝ) ∧ ∃ (j : Block T.support) (z : Valuation (Nodes j)),
      UniqueCritical T β j z ∧ (singularFiber T β).ncard = repetitions T β j ∧
      (∀ v ∈ singularFiber T β, PairAt T β v) ∧ Jump T β j z := by
  obtain ⟨j,⟨z,⟨hz,hn⟩,hu⟩,hr⟩ := h.critical_block hs
  have hc : UniqueCritical T β j z := ⟨hz,hn,fun w hw hw' => hu w ⟨hw,hw'⟩,hr⟩
  exact ⟨singular_pos hz hn,j,z,hc,hc.count,
    fun v hv => (h.good.morse.fold β v hv.1 hv.2).2,hc.jump h⟩

end CQL.DistinctFolds
