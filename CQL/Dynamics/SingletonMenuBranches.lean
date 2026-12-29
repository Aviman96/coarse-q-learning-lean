module

public import CQL.Equilibrium.SingletonHitEquilibria
public import CQL.Dynamics.CoveredSingleton
public import Mathlib.Data.Set.Card

/-! December D.10–D.11. Simultaneous refinement is indexed by the
menu-wise equilibria themselves, including cross-menu ties. -/
@[expose] public section
noncomputable section
namespace CQL.HighSingleton
open Filter Set
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def menuEquilibria : Set (Valuation S) := {u | MenuWiseStrict T.support u ∧ u ∈ veSet T}

theorem menu_equilibria_finite (single : ∀ i : S, {i} ∈ T.support.menus) :
    (menuEquilibria T).Finite := by
  let f := fun (a : Selector T.support) (s : S) => baseMean T (pureProfile a) s
  apply (Set.finite_range f).subset
  rintro v ⟨hm,q,he⟩
  obtain ⟨a,hs⟩ := (menuWiseStrict_iff_exists_strictSelector _ _).mp hm
  obtain rfl := (hs.greedy_iff q).mp he.1
  refine ⟨a,funext fun s => ?_⟩
  exact (div_eq_iff (selection_pos_of_singletons T single (pureProfile a) s).ne').mpr (he.2 s).symm

def StableAt (β : Sensitivity) (v : Valuation S) : Prop :=
  IsSVE T β v ∧ LocallyExponentiallyStable univ (IsNormalizedTrajectoryOn T β) v ∧
  LocallyExponentiallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) (v,propensity T β v)

def MenuBranches (V : ↥(menuEquilibria T) → Set (Valuation S))
    (p : ↥(menuEquilibria T) → Sensitivity → Valuation S) (B : Sensitivity) : Prop :=
  (∀ e, IsOpen (V e) ∧ e.val ∈ V e ∧ Tendsto (p e) atTop (𝓝 e.val)) ∧
  Pairwise (fun i j => Disjoint (V i) (V j)) ∧
  ∀ β ≥ B, ∀ e, p e β ∈ V e ∧ StableAt T β (p e β) ∧
    ∀ w ∈ V e, IsSVE T β w → w = p e β

/-- All menu-wise strict VE, on disjoint neighborhoods and one common tail. -/
theorem simultaneous_menu_branches (single : ∀ i : S, {i} ∈ T.support.menus) :
    ∃ V p B, MenuBranches T V p B := by
  classical
  let E := ↥(menuEquilibria T)
  have finite := menu_equilibria_finite T single
  let _ : Finite E := finite
  have per (e : E) := covered_strict_branch T single e.property.1 e.property.2
  choose U b path hU hl hall using per
  obtain ⟨O,hO,sep⟩ := finite.t2_separation
  let V := fun e : E => interior (U e) ∩ O e.val
  have openV (e : E) : IsOpen (V e) := isOpen_interior.inter (hO e.val).2
  have memV (e : E) : e.val ∈ V e := ⟨mem_interior_iff_mem_nhds.2 (hU e),(hO e.val).1⟩
  have disj : Pairwise (fun i j : E => Disjoint (V i) (V j)) := by
    intro i j hne
    exact (sep i.property j.property (fun he => hne (Subtype.ext he))).mono inter_subset_right inter_subset_right
  have event (e : E) : ∀ᶠ β in atTop, b e ≤ β ∧ path e β ∈ V e :=
    (eventually_ge_atTop (b e)).and ((hl e).eventually ((openV e).mem_nhds (memV e)))
  obtain ⟨B,hB⟩ := eventually_atTop.1 (eventually_all.mpr event)
  refine ⟨V,path,B,fun e => ⟨openV e,memV e,hl e⟩,disj,fun β hβ e => ?_⟩
  obtain ⟨hb,member⟩ := hB β hβ e
  obtain ⟨_,eq,unique,stable⟩ := hall e β hb
  exact ⟨member,⟨eq,stable⟩,fun w hw => unique w (interior_subset hw.1)⟩

theorem menu_branches_injective {V p B} (hb : MenuBranches T V p B)
    {β : Sensitivity} (hβ : B ≤ β) : Function.Injective (fun e => p e β) := by
  intro i j he
  change p i β = p j β at he
  by_contra ne
  exact disjoint_left.mp (hb.2.1 ne) (hb.2.2 β hβ i).1 (he.symm ▸ (hb.2.2 β hβ j).1)

theorem winner_probability {H : MenuSupport S} {β : Sensitivity} (hβ : 0 < β)
    {u : Valuation S} {a : Selector H} (ha : IsStrictSelector H u a) (ω : Menu H)
    (j : S) (hj : j ∈ ω.val) (ne : j ≠ (a ω).val) :
    logit β u ω.val j < logit β u ω.val (a ω).val := by
  rw [logit_of_mem _ _ hj,logit_of_mem _ _ (a ω).property]
  exact div_lt_div_of_pos_right (Real.exp_lt_exp.mpr
    (mul_lt_mul_of_pos_left (ha ω j hj ne) hβ)) (denom_pos _ _ ⟨j,hj⟩)

theorem eventual_winner {u : Valuation S} {a : Selector T.support} (ha : IsStrictSelector T.support u a)
    {p : Sensitivity → Valuation S} (hp : Tendsto p atTop (𝓝 u)) :
    ∀ᶠ β in atTop, IsStrictSelector T.support (p β) a := by
  have each (ω : Menu T.support) (j : S) : ∀ᶠ β in atTop,
      j ∈ ω.val → j ≠ (a ω).val → p β j < p β (a ω).val := by
    by_cases hj : j ∈ ω.val
    · by_cases ne : j = (a ω).val
      · exact .of_forall fun _ _ h => (h ne).elim
      filter_upwards [((continuous_apply j).continuousAt.tendsto.comp hp).eventually_lt
        ((continuous_apply (a ω).val).continuousAt.tendsto.comp hp) (ha ω j hj ne)] with β hβ
      exact fun _ _ => hβ
    · exact .of_forall fun _ h => (hj h).elim
  exact eventually_all.mpr fun ω => eventually_all.mpr (each ω)

end CQL.HighSingleton
