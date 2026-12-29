module

public import CQL.Ends.Branch
public import CQL.Critical.GenericCritical

/-!
# Counting distinct components and positive minimum folds

Fixed-tree input for December D.11, lines 4916–4924. Positive index is
the only sign assumption on the chosen SVE. The map from the chosen
points to graph components is injective. After removing the principal
component, if present, the minima occur at distinct sensitivities when
competition is connected. This does not impose connectivity on B.1.
-/

@[expose] public section
noncomputable section
namespace CQL.Ends
open Set Filter Direct Degree Folds Regularity ExpTangent Critical Tail
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
    {T : ReducedTree S} {β γ B A : Sensitivity} {U V : Set (ℝ × Valuation S)}
    {v w : Valuation S} {ι : Type*} [Fintype ι]

theorem MinimumFold.separate (h : GenericGraph T) (hc : HighSingleton.Connected T)
    (hu : Component T U) (hv : Component T V) (huv : U ≠ V)
    (hp : MinimumFold T U β v) (hq : MinimumFold T V γ w) : β ≠ γ := by
  rintro rfl
  have he := h.2 hc _ _ _ hp.equilibrium hp.singular hq.equilibrium hq.singular
  subst w
  exact huv (hu.eq_of_common hv hp.point hq.point)

theorem Component.unbounded_of_high (hu : Component T U)
    (hb : IsGreatest (insert (0:ℝ) (exceptional T)) (B : ℝ)) (hβ : B < β)
    (hv : v ∈ slices U β) : ¬ Bornology.IsBounded U := by
  obtain ⟨A,ha,n,_,b,_,_,hs,_⟩ := high_branches T
  have he : B = A := Subtype.ext (hb.unique ha)
  subst A
  exact (hu.high_iff hs hβ).mp ⟨v,hv⟩

/-- All indices except at most one label distinct nonprincipal components.
The minimum levels and fold points are specified on exactly that subset. -/
structure ComponentCount (T : ReducedTree S) (C : ι → Set (ℝ × Valuation S)) : Prop where
  components : ∀ i, Component T (C i) ∧ ¬ Bornology.IsBounded (C i)
  injective : Function.Injective C
  minima : ∃ (I : Finset ι) (m : ι → Sensitivity) (x : ι → Valuation S),
    Fintype.card ι - 1 ≤ I.card ∧ (∀ i, i ∈ I ↔ C i ≠ principal T) ∧
    (∀ i ∈ I, MinimumFold T (C i) (m i) (x i)) ∧
    (HighSingleton.Connected T → InjOn m I)

theorem count_components (h : GenericGraph T) {C : ι → Set (ℝ × Valuation S)}
    (hc : ∀ i, Component T (C i) ∧ ¬ Bornology.IsBounded (C i))
    (hi : Function.Injective C) : ComponentCount T C := by
  classical
  let I := Finset.univ.filter fun i => C i ≠ principal T
  have hI (i : ι) : i ∈ I ↔ C i ≠ principal T := by simp [I]
  have low : Fintype.card ι - 1 ≤ I.card := by
    let J := Finset.univ.filter fun i => ¬ C i ≠ principal T
    have hj : J.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro i h₁ j h₂
      exact hi ((not_not.mp (Finset.mem_filter.mp h₁).2).trans
        (not_not.mp (Finset.mem_filter.mp h₂).2).symm)
    have ht : I.card + J.card = Fintype.card ι :=
      (Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun i => C i ≠ principal T)).trans Finset.card_univ
    omega
  choose! m x hm using fun i (h' : i ∈ I) => (hc i).1.minimum_fold h.1 ((hI i).mp h')
  refine ⟨hc,hi,I,m,x,low,hI,hm,?_⟩
  intro hconn i h₁ j h₂ he
  by_contra hn
  exact (hm i h₁).separate h hconn (hc i).1 (hc j).1 (hi.ne hn) (hm j h₂) he

def atPoint (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) :=
  connectedComponentIn (equilibriumGraph T) ((β:ℝ),v)

theorem positive_points (h : GenericGraph T)
    (hb : IsGreatest (insert (0:ℝ) (exceptional T)) (B : ℝ)) (hβ : B < β)
    (z : ι → Valuation S) (hi : Function.Injective z)
    (hz : ∀ i, IsSVE T β (z i) ∧ equilibriumIndex T β (z i) = 1) :
    ComponentCount T (fun i => atPoint T β (z i)) := by
  have hu (i : ι) : Component T (atPoint T β (z i)) :=
    ⟨_,graph_point T (hz i).1,rfl⟩
  have hv (i : ι) : z i ∈ slices (atPoint T β (z i)) β :=
    mem_connectedComponentIn (graph_point T (hz i).1)
  refine count_components h (fun i => ⟨hu i,(hu i).unbounded_of_high hb hβ (hv i)⟩) ?_
  intro i j he
  change atPoint T β (z i) = atPoint T β (z j) at he
  have hj : z j ∈ slices (atPoint T β (z i)) β := by rw [he]; exact hv j
  exact hi ((hu i).unique_positive h.1 hb hβ (hv i) hj (hz i).2 (hz j).2)

theorem eventually_positive_points (h : GenericGraph T) :
    ∀ᶠ β : Sensitivity in atTop, ∀ z : ι → Valuation S, Function.Injective z →
      (∀ i, IsSVE T β (z i) ∧ equilibriumIndex T β (z i) = 1) →
      ComponentCount T (fun i => atPoint T β (z i)) := by
  obtain ⟨B,hb,_⟩ := final_interval T (finite_exceptional T)
  exact (eventually_gt_atTop B).mono (fun _ hβ => positive_points h hb hβ)

/-- Distinctness and the positive sign need only be checked once.
One assignment works at every level of the selected final interval. -/
theorem positive_branches (h : GenericGraph T)
    (hb : IsGreatest (insert (0:ℝ) (exceptional T)) (B : ℝ)) (hba : B ≤ A) (hβ : A < β)
    (f : ι → Sensitivity → Valuation S) (hf : ∀ i, Selection T A (f i))
    (hi : Function.Injective (fun i => f i β))
    (hp : ∀ i, equilibriumIndex T β (f i β) = 1) :
    ∃ C : ι → Set (ℝ × Valuation S), ComponentCount T C ∧
      ∀ i, ∀ t > A, f i t ∈ slices (C i) t ∧ equilibriumIndex T t (f i t) = 1 := by
  have hc := positive_points h hb (hba.trans_lt hβ) _ hi
    (fun i => ⟨(hf i).equilibrium _ hβ,hp i⟩)
  refine ⟨_,hc,fun i t ht => ⟨?_,((hf i).index hb hba ht hβ).trans (hp i)⟩⟩
  exact (hf i).component (hc.components i).1 hβ ht
    (mem_connectedComponentIn (graph_point T ((hf i).equilibrium _ hβ)))

end CQL.Ends
