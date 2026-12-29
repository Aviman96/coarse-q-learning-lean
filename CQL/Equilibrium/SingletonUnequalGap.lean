module

public import CQL.Equilibrium.SingletonMassGap

/-! The finite menu injection in December Appendix D.14. The feasible
choice profile and its actual selection frequencies can be arbitrary. -/
@[expose] public section
noncomputable section

open Finset
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

/-- All positive menus and inclusion-monotone masses, allowing unequal singleton masses. -/
structure FullMonotone : Prop where
  full : ∀ ω : Finset S, ω.Nonempty → ω ∈ T.support.menus
  monotone : ∀ ω ν : Finset S, ω ⊆ ν → mass0 T ω ≤ mass0 T ν

def addClass (full : FullMonotone T) (ω : Menu T.support) (j : S) : Menu T.support :=
  ⟨insert j ω.val,full.full _ (insert_nonempty _ _)⟩

theorem FullMonotone.assumptions (full : FullMonotone T) (two : 2 ≤ Fintype.card S) : Assumptions T := by
  refine ⟨two,?_,fun i => full.full _ (singleton_nonempty i)⟩
  intro i j
  by_cases same : i = j
  · subst j; exact .refl
  · let row : Menu T.support := ⟨{i,j},full.full _ (insert_nonempty _ _)⟩
    exact .single ⟨same,row,(mem_pairMenus T i j).2 ⟨mem_insert_self _ _,mem_insert_of_mem (mem_singleton_self _)⟩⟩

theorem MonotoneMenus.toFull {m : ℝ} (full : MonotoneMenus T m) : FullMonotone T := ⟨full.full,full.monotone⟩

theorem mass_gap_unequal (h : Assumptions T) (full : FullMonotone T) (q : ChoiceProfile T.support)
    (i j : S) (exclude : ∀ ω, 0 < q.val ω i → j ∉ ω.val)
    (wins : ∀ ω, 0 < q.val ω i → q.val (addClass T full ω j) j = 1) :
    mass0 T {j} + selectionMass T q i ≤ selectionMass T q j := by
  let A := positiveRows T q i
  let f := fun ω => addClass T full ω j
  let row := singletonRow T h j
  have pos (ω : Menu T.support) (hω : ω ∈ A) : 0 < q.val ω i := (mem_filter.mp hω).2
  have inj : Set.InjOn f (↑A) := by
    intro ω hω ν hν he
    have eq := congrArg (fun x : Menu T.support => x.val.erase j) he
    simp only [f, addClass, erase_insert (exclude ω (pos ω hω)), erase_insert (exclude ν (pos ν hν))] at eq
    exact Subtype.ext eq
  have disjoint : row ∉ A.image f := by
    rintro hr
    obtain ⟨ω,hω,he⟩ := mem_image.mp hr
    obtain ⟨s,hs⟩ := T.support.menu_ne ω.val ω.property
    have hs' : s ∈ (f ω).val := mem_insert_of_mem hs
    rw [he] at hs'
    have hsj : s = j := mem_singleton.mp hs'
    exact exclude ω (pos ω hω) (hsj ▸ hs)
  let weight := fun ω : Menu T.support => T.parameters.mass ω * q.val ω j
  have total : ∑ ν ∈ insert row (A.image f), weight ν ≤ ∑ ν, weight ν :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ν _ _ => mul_nonneg (T.parameters.mass_pos ν).le (q.nonneg ν j)
  rw [sum_insert disjoint, sum_image inj] at total
  have roweq : weight row = mass0 T {j} := by
    change T.parameters.mass row * q.val row j = mass0 T {j}
    rw [single_probability T h q j, mul_one, mass0_of_mem T (h.singleton j)]
    rfl
  rw [roweq] at total
  have term (ω : Menu T.support) (hω : ω ∈ A) : T.parameters.mass ω * q.val ω i ≤ weight (f ω) := by
    change T.parameters.mass ω*q.val ω i ≤ T.parameters.mass (f ω)*q.val (addClass T full ω j) j
    rw [wins ω (pos ω hω),mul_one]
    calc
      _ ≤ T.parameters.mass ω := (mul_le_mul_of_nonneg_left (q.le_one ω i) (T.parameters.mass_pos ω).le).trans_eq (mul_one _)
      _ ≤ T.parameters.mass (f ω) := by
        simpa only [mass0_of_mem T ω.property,mass0_of_mem T (f ω).property] using
          (full.monotone ω.val (f ω).val (subset_insert j ω.val))
  rw [positiveRows_sum T q i, selectionMass_eq_sum_univ T q j]
  exact (add_le_add le_rfl (sum_le_sum term)).trans total

/-- At a strict valuation gap the higher class wins every enlarged menu alone. -/
theorem mass_gap_of_greedy_unequal (h : Assumptions T) (full : FullMonotone T)
    {q : ChoiceProfile T.support} {v : Valuation S} (greedy : Greedy T.support v q) {i j : S} (hv : v i < v j) :
    mass0 T {j} + selectionMass T q i ≤ selectionMass T q j := by
  apply mass_gap_unequal T h full q i j
  · intro ω hp hj
    exact hv.not_ge ((greedy ω i hp).2 j hj)
  · intro ω hp
    let ν := addClass T full ω j
    have single (t : S) (ht : t ∈ ν.val) (hne : t ≠ j) : q.val ν t = 0 := by
      by_contra hn
      have positive := lt_of_le_of_ne (q.nonneg ν t) (Ne.symm hn)
      have higher := (greedy ν t positive).2 j (mem_insert_self _ _)
      have lower := (greedy ω i hp).2 t ((mem_insert.mp ht).resolve_left hne)
      linarith
    have eq := q.sum_row ν
    rw [sum_eq_single j single (fun hn => (hn (mem_insert_self _ _)).elim)] at eq
    exact eq

end CQL.HighSingleton
