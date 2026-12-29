module

public import CQL.DistinctFolds.Cofactors
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# Products over actual competition components

Only labels attained by some class are used. The states are functions
on disjoint vertex sets. Their assembly is a bijection, both without
constraints and when each component is restricted to a prescribed
subset. The determinant criterion is also a product over these labels.
-/

@[expose] public section
noncomputable section
namespace CQL.DistinctFolds
open Folds Critical BlockDeterminants Regularity Finset
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

abbrev Block (H : MenuSupport S) := ↥(univ.image (label H))

def index (H : MenuSupport S) (k : S) : Block H := ⟨label H k,mem_image_of_mem _ (mem_univ k)⟩

theorem has_rep (i : Block H) : ∃ k, index H k = i := by
  obtain ⟨k,_,hk⟩ := mem_image.mp i.property
  exact ⟨k,Subtype.ext hk⟩

def rep (i : Block H) := Classical.choose (has_rep i)

@[simp] theorem index_rep (i : Block H) : index H (rep i) = i := Classical.choose_spec (has_rep i)

abbrev Nodes (i : Block H) := Vertex H (rep i)

theorem index_iff {k : S} {i : Block H} : index H k = i ↔ k ∈ component H (rep i) := by
  have he : index H (rep i) = index H k ↔ Linked H (rep i) k :=
    Subtype.ext_iff.trans label_eq
  rw [index_rep] at he
  rw [eq_comm,he,mem_component]

theorem connected_unique (h : GraphConnected H) (i j : Block H) : i = j := by
  exact (index_rep i).symm.trans ((Subtype.ext (label_eq.mpr (h (rep i) (rep j)))).trans
    (index_rep j))

def vertices (H : MenuSupport S) : ((i : Block H) × Nodes i) ≃ S :=
  Equiv.ofBijective (fun p => p.2.val) (by
    constructor
    · rintro ⟨i,u⟩ ⟨j,w⟩ (he : u.val = w.val)
      have hi : index H u.val = i := index_iff.mpr u.property
      have hj : index H w.val = j := index_iff.mpr w.property
      have hij := hi.symm.trans ((congrArg (index H) he).trans hj)
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext he)
    · exact fun k => ⟨⟨index H k,k,index_iff.mp rfl⟩,rfl⟩)

def restrict (H : MenuSupport S) (v : Valuation S) (i : Block H) : Valuation (Nodes i) :=
  v ∘ Subtype.val

def assemble (H : MenuSupport S) (u : ∀ i : Block H, Valuation (Nodes i)) : Valuation S :=
  fun k => Sigma.uncurry u ((vertices H).symm k)

@[simp] theorem restrict_assemble (u : ∀ i : Block H, Valuation (Nodes i)) (i : Block H) :
    restrict H (assemble H u) i = u i := by
  funext k
  change Sigma.uncurry u ((vertices H).symm (vertices H ⟨i,k⟩)) = u i k
  rw [Equiv.symm_apply_apply]
  rfl

theorem restrict_injective (H : MenuSupport S) : Function.Injective (restrict H) := by
  intro v w h
  funext k
  exact congrFun (congrFun h (index H k)) ⟨k,index_iff.mp rfl⟩

abbrev tree (T : ReducedTree S) (i : Block T.support) : ReducedTree (Nodes i) :=
  blockTree T (rep i)

variable (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)

theorem isSVE_iff : IsSVE T β v ↔
    ∀ i, IsSVE (tree T i) β (restrict T.support v i) := by
  constructor
  · intro hv i
    exact (sve_blocks T β v).mp hv (rep i)
  intro h
  apply restrict_injective T.support
  funext i
  exact (show restrict T.support v i = assessment (tree T i) β (restrict T.support v i)
    from h i).trans (block_assessment T (rep i) β v)

/-- Exact product equivalence, including empty component fibers. -/
def fiberEquiv (A : ∀ i : Block H, Set (Valuation (Nodes i))) (B : Set (Valuation S))
    (h : ∀ w, w ∈ B ↔ ∀ i, restrict H w i ∈ A i) :
    B ≃ (∀ i, ↥(A i)) :=
  Equiv.ofBijective (fun w i => ⟨restrict H w.val i,(h w.val).mp w.property i⟩) (by
    constructor
    · intro w z e
      exact Subtype.ext (restrict_injective H (funext fun i => congrArg Subtype.val (congrFun e i)))
    intro u
    let a (i) := (u i).val
    have hu : assemble H a ∈ B := (h _).mpr fun i => by
      rw [restrict_assemble]
      exact (u i).property
    exact ⟨⟨assemble H a,hu⟩,funext fun i => Subtype.ext (restrict_assemble a i)⟩)

theorem fiber_card (A : ∀ i : Block H, Set (Valuation (Nodes i))) (B : Set (Valuation S))
    (h : ∀ w, w ∈ B ↔ ∀ i, restrict H w i ∈ A i) :
    B.ncard = ∏ i, (A i).ncard := by
  change Nat.card B = ∏ i, Nat.card (A i)
  rw [Nat.card_congr (fiberEquiv A B h),Nat.card_pi]

theorem total_count :
    (sveSet T β).ncard = ∏ i, (sveSet (tree T i) β).ncard :=
  fiber_card (fun i => sveSet (tree T i) β) (sveSet T β) (isSVE_iff T β)

theorem orientation_product :
    orientationDet T β v =
      ∏ i, orientationDet (tree T i) β (restrict T.support v i) := by
  rw [residual_product,← prod_coe_sort]
  refine prod_congr rfl fun i _ => ?_
  unfold tree restrict
  rw [block_orientation,minorValue]
  let s := component T.support (rep i)
  rw [Subsingleton.elim (Finset.Subtype.fintype s) (Subtype.fintype (fun k => k ∈ s))]
  apply Matrix.equiv_block_det
  exact fun k => index_iff.symm.trans Subtype.ext_iff

theorem regularAt_iff : RegularAt T β v ↔
    ∀ i, RegularAt (tree T i) β (restrict T.support v i) := by
  simp_rw [← state_regular,determinant_eq]
  rw [orientation_product,prod_ne_zero_iff]
  simp

end CQL.DistinctFolds
