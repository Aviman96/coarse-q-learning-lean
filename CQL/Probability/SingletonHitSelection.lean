module

public import CQL.Dynamics.SingletonHitBranches
public import CQL.Probability.StrictSelection

/-! December Main Corollary 1, Main Theorem 6(ii) and D.11.
The same stable valuations have positive capture for every physical
realization of the shifted tree. -/
@[expose] public section
noncomputable section
namespace CQL.HighSingleton
open Filter Set
open scoped Topology
universe w
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem binary_low_equilibria (h : Assumptions T)
    (binary : ∀ i j : S, i ≠ j → {i,j} ∈ T.support.menus)
    {z : ℝ} (hz : z < -payoffRange T / hittingGap T h) :
    ∃ v : S → Valuation S, Function.Injective v ∧ ∀ i,
      IsStrictVE (shift T z) (v i) ∧ Function.Injective (v i) ∧ ∀ j, j ≠ i → v i i < v i j := by
  obtain ⟨a,ha,all⟩ := (hitting_equilibria T h).2
  obtain ⟨inj,ve⟩ := all z hz
  let H (i : S) : ↥(hittingFamily T) := ⟨Finset.univ.erase i,
    (mem_hittingFamily T).mpr (binary_minimal T binary i)⟩
  have hi : Function.Injective H := by
    intro i j he
    have eq : Finset.univ.erase i = Finset.univ.erase j := congrArg Subtype.val he
    by_contra ne
    have mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩
    exact Finset.notMem_erase i Finset.univ (eq.symm ▸ mem)
  refine ⟨fun i => selectorValues T (a (H i)) z,inj.comp hi,?_⟩
  intro i
  obtain ⟨sel,eq,strict,order⟩ := ve (H i)
  have distinct := binary_strict_order T binary strict
  refine ⟨⟨a (H i),sel,eq,distinct.injOn⟩,distinct,fun j ne => ?_⟩
  exact order j (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩) i (Finset.notMem_erase _ _)

variable {A : Type*} [Fintype A] [DecidableEq A] (D : ObjectiveModel A S)

theorem stable_selection {β : Sensitivity} {p : Valuation D.ActiveClass}
    (h : StableAt D.reducedTree β p) : ObjectiveModel.PositiveSelection.{w} D β p := by
  intro _ _ Ω _ R X P _ κ v₀ M₂ hs hm
  exact hs.positive_joint_selection hm h.1 h.2.2.locallyAsymptoticallyStable

theorem hitting_selection (U : ReducedTree D.ActiveClass) (h : Assumptions U)
    {z : ℝ} (hz : z < -payoffRange U / hittingGap U h) (actual : D.reducedTree = shift U z) :
    ∃ a V p B, HittingBranches U h z a V p B ∧
      ∀ β ≥ B, ∀ H, ObjectiveModel.PositiveSelection.{w} D β (p H β) := by
  obtain ⟨a,V,p,B,hb⟩ := hitting_branches U h hz
  refine ⟨a,V,p,B,hb,?_⟩
  intro β hβ H
  apply stable_selection D
  rw [actual]
  exact ((hb.2.2 β hβ).2 H).2.1.1

theorem menu_branch_selection (single : ∀ i, {i} ∈ D.reducedTree.support.menus) :
    ∃ V p B, MenuBranches D.reducedTree V p B ∧
      ∀ β ≥ B, ∀ e, ObjectiveModel.PositiveSelection.{w} D β (p e β) := by
  obtain ⟨V,p,B,hb⟩ := simultaneous_menu_branches D.reducedTree single
  exact ⟨V,p,B,hb,fun β hβ e => stable_selection D (hb.2.2 β hβ e).2.1⟩

/-- All designated minima at one low shift. Each branch has its own fixed
neighborhood and the same sensitivity tail works for every class and prior. -/
theorem binary_low_selection (U : ReducedTree D.ActiveClass) (h : Assumptions U)
    (binary : ∀ i j : D.ActiveClass, i ≠ j → {i,j} ∈ U.support.menus)
    {z : ℝ} (hz : z < -payoffRange U / hittingGap U h) (actual : D.reducedTree = shift U z) :
    ∃ (v : D.ActiveClass → Valuation D.ActiveClass) (V : D.ActiveClass → Set (Valuation D.ActiveClass))
      (p : D.ActiveClass → Sensitivity → Valuation D.ActiveClass) (B : Sensitivity),
      Function.Injective v ∧ (∀ i, IsStrictVE D.reducedTree (v i) ∧ Function.Injective (v i) ∧
        (∀ j, j ≠ i → v i i < v i j) ∧ V i ∈ 𝓝 (v i) ∧ Tendsto (p i) atTop (𝓝 (v i))) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧ ∀ β ≥ B,
        (range (fun i => p i β)).ncard = Fintype.card D.ActiveClass ∧
        ∀ i, p i β ∈ V i ∧ StableAt D.reducedTree β (p i β) ∧
          (∀ w ∈ V i, IsSVE D.reducedTree β w → w = p i β) ∧
          ObjectiveModel.PositiveSelection.{w} D β (p i β) := by
  obtain ⟨v,inj,low⟩ := binary_low_equilibria U h binary hz
  have strict (i : D.ActiveClass) : IsStrictVE D.reducedTree (v i) := by rw [actual]; exact (low i).1
  have mem (i : D.ActiveClass) : v i ∈ menuEquilibria D.reducedTree := by
    obtain ⟨a,sel,ve,_⟩ := strict i
    exact ⟨(menuWiseStrict_iff_exists_strictSelector _ _).mpr ⟨a,sel⟩,_,ve⟩
  let e (i : D.ActiveClass) : ↥(menuEquilibria D.reducedTree) := ⟨v i,mem i⟩
  have ei : Function.Injective e := fun _ _ he => inj (congrArg Subtype.val he)
  have single : ∀ i, {i} ∈ D.reducedTree.support.menus := by rw [actual]; exact h.singleton
  obtain ⟨V,p,B,hb,hs⟩ := menu_branch_selection.{w} D single
  refine ⟨v,fun i => V (e i),fun i => p (e i),B,inj,?_,?_,?_⟩
  · intro i
    obtain ⟨op,inside,tend⟩ := hb.1 (e i)
    exact ⟨strict i,(low i).2.1,(low i).2.2,op.mem_nhds inside,tend⟩
  · intro i j ne
    exact hb.2.1 (fun he => ne (ei he))
  · intro β hβ
    have pi' : Function.Injective (fun i => p (e i) β) := (menu_branches_injective _ hb hβ).comp ei
    refine ⟨?_,fun i => ?_⟩
    · rw [ncard_range_of_injective pi',Nat.card_eq_fintype_card]
    · obtain ⟨inside,st,unique⟩ := hb.2.2 β hβ (e i)
      exact ⟨inside,st,unique,hs β hβ (e i)⟩

end CQL.HighSingleton
