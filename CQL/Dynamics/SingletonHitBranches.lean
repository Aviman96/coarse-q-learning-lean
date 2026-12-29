module

public import CQL.Dynamics.SingletonMenuBranches

/-! December D.11. The number h counts actual distinct stable SVE
at every sensitivity on one tail, with no genericity restriction. -/
@[expose] public section
noncomputable section
namespace CQL.HighSingleton
open Filter Set
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def StableWinners (a : Selector T.support) (β : Sensitivity) (v : Valuation S) : Prop :=
  StableAt T β v ∧ IsStrictSelector T.support v a ∧
  ∀ (ω : Menu T.support) j, j ∈ ω.val → j ≠ (a ω).val →
    logit β v ω.val j < logit β v ω.val (a ω).val

def HittingBranches (h : Assumptions T) (z : ℝ)
    (a : ↥(hittingFamily T) → Selector T.support)
    (V : ↥(hittingFamily T) → Set (Valuation S))
    (p : ↥(hittingFamily T) → Sensitivity → Valuation S) (B : Sensitivity) : Prop :=
  (∀ H, HitSelector T h H.val (a H) ∧ IsOpen (V H) ∧ selectorValues T (a H) z ∈ V H ∧
    Tendsto (p H) atTop (𝓝 (selectorValues T (a H) z))) ∧
  Pairwise (fun i j => Disjoint (V i) (V j)) ∧ ∀ β ≥ B,
    (range (fun H => p H β)).ncard = (hittingFamily T).card ∧
    ∀ H, p H β ∈ V H ∧ StableWinners (shift T z) (a H) β (p H β) ∧
      ∀ w ∈ V H, IsSVE (shift T z) β w → w = p H β

theorem hitting_branches (h : Assumptions T) {z : ℝ} (hz : z < -payoffRange T / hittingGap T h) :
    ∃ a V p B, HittingBranches T h z a V p B := by
  classical
  obtain ⟨a,ha,all⟩ := (hitting_equilibria T h).2
  obtain ⟨inj,ve⟩ := all z hz
  let e (H : ↥(hittingFamily T)) : ↥(menuEquilibria (shift T z)) :=
    ⟨selectorValues T (a H) z,(ve H).2.2.1,_,(ve H).2.1⟩
  have ei : Function.Injective e := fun _ _ he => inj (congrArg Subtype.val he)
  obtain ⟨V,p,B,hb⟩ := simultaneous_menu_branches (shift T z) h.singleton
  have win (H : ↥(hittingFamily T)) := eventual_winner T (ve H).1 (hb.1 (e H)).2.2
  obtain ⟨B',hb'⟩ := eventually_atTop.mp ((eventually_ge_atTop B).and
    ((eventually_gt_atTop (0 : Sensitivity)).and (eventually_all.mpr win)))
  refine ⟨a,fun H => V (e H),fun H => p (e H),B',fun H => ⟨ha H,hb.1 (e H)⟩,?_,?_⟩
  · intro H K ne
    exact hb.2.1 (fun he => ne (ei he))
  · intro β hβ
    obtain ⟨high,pos,hw⟩ := hb' β hβ
    refine ⟨?_,fun H => ?_⟩
    · have inj' : Function.Injective (fun H => p (e H) β) := (menu_branches_injective _ hb high).comp ei
      rw [ncard_range_of_injective inj',Nat.card_eq_fintype_card,Fintype.card_coe]
    · obtain ⟨mem,stable,unique⟩ := hb.2.2 β high (e H)
      exact ⟨mem,⟨stable,hw H,winner_probability pos (hw H)⟩,unique⟩

theorem stable_count (h : Assumptions T) {z : ℝ} (hz : z < -payoffRange T / hittingGap T h) :
    ∀ᶠ β in atTop, ∃ E : Finset (Valuation S), E.card = (hittingFamily T).card ∧
      ∀ v ∈ E, StableAt (shift T z) β v := by
  classical
  obtain ⟨a,V,p,B,hb⟩ := hitting_branches T h hz
  filter_upwards [eventually_ge_atTop B] with β hβ
  obtain ⟨size,points⟩ := hb.2.2 β hβ
  let E := range (fun H => p H β)
  have he : E.Finite := finite_range _
  refine ⟨he.toFinset,?_,?_⟩
  · exact (Set.ncard_eq_toFinset_card E he).symm.trans size
  · intro v hv
    obtain ⟨H,rfl⟩ := he.mem_toFinset.mp hv
    exact (points H).2.1.1

theorem binary_strict_order (binary : ∀ i j : S, i ≠ j → {i,j} ∈ T.support.menus)
    {u : Valuation S} (strict : MenuWiseStrict T.support u) : Function.Injective u := by
  intro i j he
  by_contra ne
  let ω : Menu T.support := ⟨{i,j},binary _ _ ne⟩
  obtain ⟨a,ha⟩ := (menuWiseStrict_iff_exists_strictSelector _ _).mp strict
  have hj : j ∈ ω.val := Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  rcases Finset.mem_insert.mp (a ω).property with hw | hw
  · exact (ha ω j hj (by rw [hw]; exact Ne.symm ne)).ne (he.symm.trans (congrArg u hw.symm))
  · have eq := Finset.mem_singleton.mp hw
    exact (ha ω i (Finset.mem_insert_self _ _) (by rw [eq]; exact ne)).ne (he.trans (congrArg u eq.symm))

end CQL.HighSingleton
