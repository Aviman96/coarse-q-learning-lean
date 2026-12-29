module

public import CQL.Equilibrium.HighSingletonTies

/-! The finite menu injection in Appendix D.5, lines 2122–2140. The feasible
choice profile and its actual selection frequencies can be arbitrary. -/
@[expose] public section
noncomputable section

open Finset
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

structure MonotoneMenus (q : ℝ) : Prop where
  full : ∀ ω : Finset S, ω.Nonempty → ω ∈ T.support.menus
  mass : ∀ s, mass0 T {s} = q
  positive : 0 < q
  monotone : ∀ ω ν : Finset S, ω ⊆ ν → mass0 T ω ≤ mass0 T ν

def withClass {m : ℝ} (full : MonotoneMenus T m) (ω : Menu T.support) (j : S) : Menu T.support :=
  ⟨insert j ω.val,full.full _ (insert_nonempty _ _)⟩

def positiveRows (q : ChoiceProfile T.support) (s : S) : Finset (Menu T.support) :=
  univ.filter fun ω => 0 < q.val ω s

theorem positiveRows_sum (q : ChoiceProfile T.support) (s : S) :
    selectionMass T q s = ∑ ω ∈ positiveRows T q s, T.parameters.mass ω * q.val ω s := by
  rw [selectionMass_eq_sum_univ]
  symm
  apply sum_subset (subset_univ _)
  intro ω _ hω
  have hn : ¬ 0 < q.val ω s := by simpa [positiveRows] using hω
  rw [le_antisymm (le_of_not_gt hn) (q.nonneg ω s), mul_zero]

theorem mass_gap {m : ℝ} (h : Assumptions T) (full : MonotoneMenus T m) (q : ChoiceProfile T.support)
    (i j : S) (exclude : ∀ ω, 0 < q.val ω i → j ∉ ω.val)
    (wins : ∀ ω, 0 < q.val ω i → q.val (withClass T full ω j) j = 1) :
    m + selectionMass T q i ≤ selectionMass T q j := by
  let A := positiveRows T q i
  let f := fun ω => withClass T full ω j
  let row := singletonRow T h j
  have pos (ω : Menu T.support) (hω : ω ∈ A) : 0 < q.val ω i := (mem_filter.mp hω).2
  have inj : Set.InjOn f (↑A) := by
    intro ω hω ν hν he
    have eq := congrArg (fun x : Menu T.support => x.val.erase j) he
    simp only [f, withClass, erase_insert (exclude ω (pos ω hω)), erase_insert (exclude ν (pos ν hν))] at eq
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
  have roweq : weight row = m := by
    change T.parameters.mass row * q.val row j = m
    rw [single_probability T h q j, mul_one, ← full.mass j, mass0_of_mem T (h.singleton j)]
    rfl
  rw [roweq] at total
  have term (ω : Menu T.support) (hω : ω ∈ A) : T.parameters.mass ω * q.val ω i ≤ weight (f ω) := by
    change T.parameters.mass ω*q.val ω i ≤ T.parameters.mass (f ω)*q.val (withClass T full ω j) j
    rw [wins ω (pos ω hω),mul_one]
    calc
      _ ≤ T.parameters.mass ω := (mul_le_mul_of_nonneg_left (q.le_one ω i) (T.parameters.mass_pos ω).le).trans_eq (mul_one _)
      _ ≤ T.parameters.mass (f ω) := by
        simpa only [mass0_of_mem T ω.property,mass0_of_mem T (f ω).property] using
          (full.monotone ω.val (f ω).val (subset_insert j ω.val))
  rw [positiveRows_sum T q i, selectionMass_eq_sum_univ T q j]
  exact (add_le_add le_rfl (sum_le_sum term)).trans total

/-- At a strict valuation gap the higher class wins every enlarged menu alone. -/
theorem mass_gap_of_greedy {m : ℝ} (h : Assumptions T) (full : MonotoneMenus T m)
    {q : ChoiceProfile T.support} {v : Valuation S} (greedy : Greedy T.support v q) {i j : S} (hv : v i < v j) :
    m + selectionMass T q i ≤ selectionMass T q j := by
  apply mass_gap T h full q i j
  · intro ω hp hj
    exact hv.not_ge ((greedy ω i hp).2 j hj)
  · intro ω hp
    let ν := withClass T full ω j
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
