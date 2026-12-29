module

public import CQL.Dynamics.LowTrace
public import CQL.Probability.SingletonHitSelection

/-! December D.11. The same choice of branches, neighborhoods and
threshold works for uniqueness, both exponential stability estimates,
the count, capture, and the expanding root at every remaining SVE. -/
@[expose] public section
noncomputable section
namespace CQL.HighSingleton
open Filter Set
universe w
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def Expanding (β : Sensitivity) (v : Valuation S) : Prop :=
  ∃ w ∈ complexCharacteristicRoots (normalizedJacobian T β v),
    0 < w.re ∧ w ∈ complexCharacteristicRoots (jointTangentJacobian T β v)

def BranchClassification (n : ℕ) (V : ↥(menuEquilibria T) → Set (Valuation S))
    (p : ↥(menuEquilibria T) → Sensitivity → Valuation S) (B : Sensitivity) : Prop :=
  MenuBranches T V p B ∧ ∀ β ≥ B,
    n ≤ (range (fun e => p e β)).ncard ∧
    ∀ v, IsSVE T β v → v ∉ range (fun e => p e β) → Expanding T β v

theorem low_shift_classification (h : Assumptions T) {z : ℝ} (hz : z < -payoffRange T / hittingGap T h) :
    ∃ V p B, BranchClassification (shift T z) (hittingFamily T).card V p B := by
  classical
  obtain ⟨V,p,B,hb⟩ := simultaneous_menu_branches (shift T z) h.singleton
  let U := ⋃ e, V e
  have op : IsOpen U := isOpen_iUnion fun e => (hb.1 e).1
  have cover : menuEquilibria (shift T z) ⊆ U :=
    fun e he => mem_iUnion.mpr ⟨⟨e,he⟩,(hb.1 ⟨e,he⟩).2.1⟩
  obtain ⟨B',unstable⟩ := low_shift_others_unstable T h hz op cover
  obtain ⟨a,_,all⟩ := (hitting_equilibria T h).2
  obtain ⟨inj,ve⟩ := all z hz
  let e (H : ↥(hittingFamily T)) : ↥(menuEquilibria (shift T z)) :=
    ⟨selectorValues T (a H) z,(ve H).2.2.1,_,(ve H).2.1⟩
  have ei : Function.Injective e := fun _ _ he => inj (congrArg Subtype.val he)
  refine ⟨V,p,max B B',⟨hb.1,hb.2.1,fun β high => hb.2.2 β (le_of_max_le_left high)⟩,?_⟩
  intro β high
  have highB := le_of_max_le_left high
  constructor
  · let _ : Finite ↥(menuEquilibria (shift T z)) := menu_equilibria_finite _ h.singleton
    rw [ncard_range_of_injective (menu_branches_injective _ hb highB),
      ← Fintype.card_coe (hittingFamily T),← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective e ei
  · intro v hv other
    apply unstable β (le_of_max_le_right high) v hv
    intro inside
    obtain ⟨i,hi⟩ := mem_iUnion.mp inside
    exact other ⟨i,((hb.2.2 β highB i).2.2 _ hi hv).symm⟩

variable {A : Type*} [Fintype A] [DecidableEq A] (D : ObjectiveModel A S)

theorem low_shift_capture (U : ReducedTree D.ActiveClass) (h : Assumptions U)
    {z : ℝ} (hz : z < -payoffRange U / hittingGap U h) (actual : D.reducedTree = shift U z) :
    ∃ V p B, BranchClassification D.reducedTree (hittingFamily U).card V p B ∧
      ∀ β ≥ B, (∀ e, ObjectiveModel.PositiveSelection.{w} D β (p e β)) ∧
        ∀ v, IsSVE D.reducedTree β v → ¬ Expanding D.reducedTree β v →
          ObjectiveModel.PositiveSelection.{w} D β v := by
  have he : ∃ V p B, BranchClassification D.reducedTree (hittingFamily U).card V p B := by
    rw [actual]
    exact low_shift_classification U h hz
  obtain ⟨V,p,B,hb⟩ := he
  refine ⟨V,p,B,hb,?_⟩
  intro β high
  have sel (i : ↥(menuEquilibria D.reducedTree)) : ObjectiveModel.PositiveSelection.{w} D β (p i β) :=
    stable_selection D (hb.1.2.2 β high i).2.1
  refine ⟨sel,?_⟩
  intro v hv hn
  have mem := not_not.mp (mt ((hb.2 β high).2 v hv) hn)
  obtain ⟨i,rfl⟩ := mem
  exact @sel i

end CQL.HighSingleton
