module

public import CQL.MenuScores.Counting
public import CQL.Core.HarmonicIdentities

/-!
# State and observation counts in §5.2

The same recursion can retain the menu or forget it. These identities hold
pathwise, including at the first visit and on arbitrary missed dates.
-/

@[expose] public section
noncomputable section

namespace CQL.MenuScores

variable {S : Type*} [DecidableEq S]

/-- Precisely one real valuation and one natural visit count per label. -/
abbrev Memory (S : Type*) := Valuation S × (S → ℕ)

def memory (κ : Prior S) (v₀ : Valuation S) (z : ℕ → S) (y : ℕ → ℝ) (k : ℕ) :
    Memory S := (learningValuation κ v₀ z y k, visitsBefore z k)

/-- One chosen label and one real response suffice to advance the stored state. -/
def update (κ : Prior S) (m : Memory S) (s : S) (r : ℝ) : Memory S :=
  (fun t => if s = t then m.1 t + 1 / (κ.val t + m.2 t + 1) * (r - m.1 t) else m.1 t,
   fun t => if s = t then m.2 t + 1 else m.2 t)

theorem memory_succ (κ : Prior S) (v₀ : Valuation S) (z : ℕ → S) (y : ℕ → ℝ) (k : ℕ) :
    memory κ v₀ z y (k+1) = update κ (memory κ v₀ z y k) (z k) (y k) := by
  refine Prod.ext (funext fun s => ?_) (funext fun s => ?_)
  · by_cases h : z k = s <;>
      simp [memory,update,learningValuation_succ,visitIndicator,gain,h]
  · apply Nat.cast_injective (R := ℝ)
    by_cases h : z k = s <;> simp [memory,update,visitsBefore_succ,visitIndicator,h]

variable [Fintype S] {H : MenuSupport S}

/-- No choice information is lost when the actual menu and class are stored as an incidence. -/
theorem incidence_eq (j i : Incidence H) :
    j = i ↔ j.1 = i.1 ∧ j.2.val = i.2.val := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rcases i with ⟨w,s⟩
    rcases j with ⟨u,t⟩
    change u = w ∧ t.val = s.val → _
    rintro ⟨rfl,h⟩
    rw [Subtype.ext h]

theorem pair_count (z : ℕ → Incidence H) (k : ℕ) (i : Incidence H) :
    visitsBefore z k i =
      ((Finset.range k).filter (fun j => (z j).1 = i.1 ∧ (z j).2.val = i.2.val)).card := by
  simp only [visitsBefore, incidence_eq]

theorem missed (κ : Prior (Incidence H)) (v₀ : Valuation (Incidence H))
    (z : ℕ → Incidence H) (y : ℕ → ℝ) (k : ℕ) (i : Incidence H)
    (miss : (z k).1 ≠ i.1 ∨ (z k).2.val ≠ i.2.val) :
    learningValuation κ v₀ z y (k+1) i = learningValuation κ v₀ z y k i ∧
    visitsBefore z (k+1) i = visitsBefore z k i := by
  have hn : z k ≠ i := fun h => miss.elim (· ((incidence_eq _ _).mp h).1)
    (· ((incidence_eq _ _).mp h).2)
  change (memory κ v₀ z y (k+1)).1 i = _ ∧ (memory κ v₀ z y (k+1)).2 i = _
  rw [memory_succ]
  simp [update,hn,memory]

/-- Every occurrence controls the number of potential updates, even if the
class is chosen on every one of those dates. -/
theorem feedback_bound (z : ℕ → Incidence H) (k : ℕ) (i : Incidence H) :
    visitsBefore z k i ≤ ((Finset.range k).filter fun j => (z j).1 = i.1).card := by
  rw [pair_count]
  exact Finset.card_le_card fun _ h => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.1⟩

/-- Ordinary CQL pools precisely the observations of the class across menus. -/
theorem pooled (κ : Prior S) (v₀ : Valuation S) (z : ℕ → Incidence H)
    (y : ℕ → ℝ) (k : ℕ) (s : S) :
    (memory κ v₀ (fun j => (z j).2.val) y k).1 s =
      (κ.val s * v₀ s + ∑ j ∈ Finset.range k, (if (z j).2.val = s then 1 else 0) * y j) /
      (κ.val s + ((Finset.range k).filter fun j => (z j).2.val = s).card) :=
  learningValuation_eq_sampleAverage _ _ _ _ _ _

theorem pooled_weights (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) (s : S) :
    assessment T β v s =
      ∑ w : Menu T.support, conditionalWeight T β v s w * payoff0 T w.val s ∧
    (∀ w : Menu T.support, s ∉ w.val → conditionalWeight T β v s w = 0) ∧
    (∑ w, conditionalWeight T β v s w) = 1 := by
  refine ⟨?_,fun _ h => conditionalWeight_of_notMem _ _ _ _ h,sum_conditionalWeight_univ _ _ _ _⟩
  rw [assessment_eq_weightedSum]
  exact Finset.sum_subset (Finset.subset_univ _) fun w _ hw => by
    rw [conditionalWeight_of_notMem T β v s (fun h => hw (mem_menusFor.mpr h)),zero_mul]

end CQL.MenuScores
