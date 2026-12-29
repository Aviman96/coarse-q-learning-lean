module

public import CQL.ShiftGraph.Branches

/-!
# Counting distinct components without changing branch labels

The labels are the actual minimal hitting sets. A single assignment
of components works for the entire final interval. Minima for
different nonprincipal components have distinct positive levels.
-/

@[expose] public section
noncomputable section
namespace CQL.ShiftGraph
open CQL.Folds CQL.Critical CQL.HighSingleton CQL.ExpTangent CQL.Degree CQL.Ends CQL.Tail
open CQL.Regularity Set Filter MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {T : ReducedTree S} {A B D : Sensitivity} {n : ℕ}

def Assigned (T : ReducedTree S) (h : Assumptions T) (z : ℝ) : Prop :=
  ∃ a V p D, HittingBranches T h z a V p D ∧
    ∃ A ≥ D, ∃ C : ↥(hittingFamily T) → Set (ℝ × Valuation S),
      Function.Injective C ∧
      (∀ i, Component (shift T z) (C i) ∧ ¬ Bornology.IsBounded (C i)) ∧
      (∀ i, Selection (shift T z) A (p i) ∧ ∀ t > A,
        StableWinners (shift T z) (a i) t (p i t) ∧
        p i t ∈ slices (C i) t ∧ equilibriumIndex (shift T z) t (p i t) = 1) ∧
      ∃ (I : Finset ↥(hittingFamily T)) (b : ↥(hittingFamily T) → Sensitivity)
        (x : ↥(hittingFamily T) → Valuation S),
        (hittingFamily T).card - 1 ≤ I.card ∧
        (∀ i, i ∈ I ↔ C i ≠ principal (shift T z)) ∧
        (∀ i ∈ I, MinimumFold (shift T z) (C i) (b i) (x i)) ∧ InjOn b I

theorem assign (h : Assumptions T) {z : ℝ}
    (hz : z < -payoffRange T / hittingGap T h) (hg : GenericGraph (shift T z)) :
    Assigned T h z := by
  classical
  obtain ⟨a,V,p,D,hp⟩ := hitting_branches T h hz
  obtain ⟨B,hB,n,_,b,_,_,hs,_⟩ := Direct.high_branches (shift T z)
  let A := max B D
  have ha : B ≤ A := le_max_left _ _
  have hd : D ≤ A := le_max_right _ _
  have hh (t : Sensitivity) (ht : A < t) (i : ↥(hittingFamily T)) :=
    (hp.2.2 t (hd.trans ht.le)).2 i
  have sel (i : ↥(hittingFamily T)) : Selection (shift T z) A (p i) := by
    refine menu_selection (U := V i) (hp.1 i).2.1 ?_ hs ha hd
    intro t ht
    obtain ⟨hm,hw,hu⟩ := (hp.2.2 t ht).2 i
    exact ⟨hm,hw.1.1,hu⟩
  let β := A + 1
  have hβ : A < β := lt_add_of_pos_right _ zero_lt_one
  have hi : Function.Injective (fun i => p i β) := by
    intro i j he
    change p i β = p j β at he
    by_contra hn
    exact disjoint_left.mp (hp.2.1 hn) (hh β hβ i).1 (he.symm ▸ (hh β hβ j).1)
  have he (i : ↥(hittingFamily T)) :=
    stable_index hB (ha.trans_lt hβ) (hh β hβ i).2.1.1
  obtain ⟨C,hC,hp'⟩ := positive_branches hg hB ha hβ p sel hi he
  refine ⟨a,V,p,D,hp,A,hd,C,hC.injective,hC.components,
    fun i => ⟨sel i,fun t ht => ⟨(hh t ht i).2.1,hp' i t ht⟩⟩,?_⟩
  obtain ⟨I,m,x,hi',he',hm,hin⟩ := hC.minima
  rw [Fintype.card_coe] at hi'
  exact ⟨I,m,x,hi',he',hm,hin h.connected⟩

end CQL.ShiftGraph
