module

public import CQL.RankingClocks.Ordering

/-! # The common lottery over rankings -/

@[expose] public section
noncomputable section
namespace CQL.RankingClocks
open Set MeasureTheory Function
open scoped Classical
variable {S : Type*} [Fintype S] [DecidableEq S] (θ : Valuation S)

def law (r : ClassRanking S) := (clocks θ).real {x | order x = r}

theorem event (p : ClassRanking S → Prop) :
    (clocks θ).real {x | p (order x)} = ∑ r, law θ r * (if p r then 1 else 0) := by
  let := probability θ
  let E := fun r : ClassRanking S => {x : S → ℝ | order x = r ∧ p r}
  have he : {x : S → ℝ | p (order x)} = ⋃ r, E r := by
    ext x
    simp [E]
  have hd : Pairwise (Disjoint on E) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ h k => hij (h.1.symm.trans k.1)
  have hm : ∀ i, MeasurableSet (E i) := fun i =>
    measurable_event (fun r => r = i ∧ p i)
  rw [he,measureReal_iUnion_fintype hd hm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : p i <;> simp [E,law,hi]

theorem total : ∑ r, law θ r = 1 := by
  let := probability θ
  simpa using (event θ (fun _ => True)).symm

theorem clock_mixture (H : MenuSupport S) :
    RankingMixture (logitProfile H 1 θ) (law θ) := by
  let := probability θ
  refine ⟨⟨fun _ => measureReal_nonneg,total θ⟩,?_⟩
  funext m i
  have he := event θ (fun r => (rankingSelector H r m).val = i)
  have hp : (clocks θ).real {x | (rankingSelector H (order x) m).val = i} =
      rankingAverage H (law θ) m i := by
    refine he.trans ?_
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : (rankingSelector H r m).val = i
    · simp [pureProfile,hr]
    · simp [pureProfile,hr,Ne.symm hr]
  rw [← hp]
  change logit 1 θ m.val i = _
  by_cases hi : i ∈ m.val
  · rw [← logit_wins θ hi]
    apply measureReal_congr
    filter_upwards [no_ties θ] with x hx
    exact (order_winner H m hx hi).symm
  have hne (x : S → ℝ) : (rankingSelector H (order x) m).val ≠ i := fun h =>
    hi (h ▸ (rankingSelector H (order x) m).property)
  simp [hi,hne]

theorem draw_before_menu {M : Type*} [MeasurableSpace M] (ν : Measure M)
    [IsProbabilityMeasure ν] (p : ClassRanking S → Prop) (A : Set M) :
    ((clocks θ).prod ν) ({x | p (order x)} ×ˢ A) =
      clocks θ {x | p (order x)} * ν A := by
  let := probability θ
  exact Measure.prod_prod _ _

end CQL.RankingClocks
