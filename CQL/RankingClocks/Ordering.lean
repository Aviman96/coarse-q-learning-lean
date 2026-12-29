module

public import CQL.RankingClocks.Race
public import CQL.Welfare.RankingOracle

/-! # A single random ordering on all classes -/

@[expose] public section
noncomputable section
namespace CQL.RankingClocks
open Set MeasureTheory Function
open scoped Classical
variable {S : Type*} [Fintype S] [DecidableEq S]

def later (x : S → ℝ) (i : S) : Finset S :=
  Finset.univ.filter fun j => x i < x j

def place (x : S → ℝ) (i : S) : Fin (Fintype.card S) :=
  ⟨(later x i).card,by
    rw [← Finset.card_univ]
    apply Finset.card_lt_card
    refine ⟨Finset.subset_univ _,fun h => ?_⟩
    have hi := h (Finset.mem_univ i)
    exact lt_irrefl _ (Finset.mem_filter.mp hi).2⟩

omit [DecidableEq S] in
theorem earlier {x : S → ℝ} {i j : S} (h : x i < x j) : place x j < place x i := by
  change (later x j).card < (later x i).card
  apply Finset.card_lt_card
  constructor
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.trans (Finset.mem_filter.mp hk).2⟩
  · intro he
    have hj : j ∈ later x i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (he hj)).2

omit [DecidableEq S] in
theorem place_bijective {x : S → ℝ} (h : Injective x) : Bijective (place x) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp⟩
  intro i j he
  apply h
  exact le_antisymm (le_of_not_gt fun hl => (earlier hl).ne he)
    (le_of_not_gt fun hl => (earlier hl).ne he.symm)

def marks (x : S → ℝ) (i j : S) : Bool := if x i < x j then true else false

def chooseOrder (m : S → S → Bool) : ClassRanking S :=
  if h : ∃ r : ClassRanking S, ∀ i j, m i j = true → r j < r i
  then h.choose else Fintype.equivFin S

def order (x : S → ℝ) : ClassRanking S := chooseOrder (marks x)

theorem strict {x : S → ℝ} (h : Injective x) {i j : S} (he : x i < x j) :
    order x j < order x i := by
  have hh : ∃ r : ClassRanking S, ∀ i j, marks x i j = true → r j < r i := by
    refine ⟨Equiv.ofBijective _ (place_bijective h),fun i j hij => ?_⟩
    exact earlier (show x i < x j from by simpa [marks] using hij)
  unfold order chooseOrder
  rw [dite_eq_left hh]
  exact hh.choose_spec i j (by simp [marks,he])

theorem measurable_event (p : ClassRanking S → Prop) :
    MeasurableSet {x : S → ℝ | p (order x)} := by
  have hm : Measurable (marks (S := S)) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    exact Measurable.ite (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j))
      measurable_const measurable_const
  exact (Set.toFinite {m : S → S → Bool | p (chooseOrder m)}).measurableSet.preimage hm

theorem order_winner (H : MenuSupport S) (m : Menu H) {x : S → ℝ} (h : Injective x)
    {i : S} (hi : i ∈ m.val) :
    (rankingSelector H (order x) m).val = i ↔ x ∈ wins m.val i := by
  let j := (rankingSelector H (order x) m).val
  have hj : j ∈ m.val := (rankingSelector H (order x) m).property
  have hmax : ∀ s ∈ m.val, order x s ≤ order x j := rankingSelector_max H _ m
  constructor
  · intro he k hk
    obtain ⟨hne,hk'⟩ := Finset.mem_erase.mp hk
    have hm := hmax k hk'
    rw [show j = i from he] at hm
    exact lt_of_le_of_ne (le_of_not_gt fun hl => (strict h hl).not_ge hm)
      (fun hh => hne (h hh.symm))
  · intro hw
    by_contra hn
    have he := hw j (Finset.mem_erase.mpr ⟨hn,hj⟩)
    exact (strict h he).not_ge (hmax i hi)

end CQL.RankingClocks
