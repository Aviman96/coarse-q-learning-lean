module

public import CQL.BlockDeterminants.Coordinates
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Components and the active subgraph

Use the co-occurrence graph of the given support. A one-menu class
can be skipped on a path because its two neighbors share that menu.
This argument applies separately in each component.
-/

@[expose] public section
noncomputable section
namespace CQL.BlockDeterminants
open Critical Finset Relation Matrix
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} {i j k : S}

abbrev Linked (H : MenuSupport S) :=
  ReflTransGen (fun i j => i ≠ j ∧ Together H i j)

theorem linked (h : Together H i j) : Linked H i j := by
  by_cases he : i = j
  · exact he ▸ ReflTransGen.refl
  exact ReflTransGen.single ⟨he,h⟩

theorem reverse_link (h : Linked H i j) : Linked H j i := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ h ih => exact (linked h.2.symm).trans ih

def component (H : MenuSupport S) (i : S) : Finset S := by
  classical
  exact univ.filter (Linked H i)

@[simp] theorem mem_component : j ∈ component H i ↔ Linked H i j := by
  classical
  simp [component]

@[simp] theorem self_component (H : MenuSupport S) (i : S) : i ∈ component H i :=
  mem_component.mpr ReflTransGen.refl

theorem component_eq : component H i = component H j ↔ Linked H i j := by
  constructor
  · intro he
    exact mem_component.mp (he.symm ▸ self_component H j)
  intro h
  ext k
  rw [mem_component,mem_component]
  exact ⟨(reverse_link h).trans,h.trans⟩

theorem whole_menu {ω : Menu H} (hi : i ∈ ω.val) (hk : k ∈ component H i) :
    ω.val ⊆ component H k := by
  intro j hj
  exact mem_component.mpr ((reverse_link (mem_component.mp hk)).trans (linked ⟨ω,hi,hj⟩))

theorem active_connected (h : Linked H i j) (hi : Active H i) (hj : Active H j) :
    ReflTransGen (fun a b => Active H a ∧ Active H b ∧ a ≠ b ∧ Together H a b) i j := by
  let R (a b : S) := Active H a ∧ Active H b ∧ a ≠ b ∧ Together H a b
  have move {a b : S} (ha : Active H a) (hb : Active H b) (hab : Together H a b) :
      ReflTransGen R a b := by
    by_cases he : a = b
    · exact he ▸ ReflTransGen.refl
    exact ReflTransGen.single ⟨ha,hb,he,hab⟩
  have path : ∃ a, Active H a ∧ ReflTransGen R i a ∧ Together H a j := by
    clear hj
    induction h with
    | refl => exact ⟨i,hi,.refl,Together.same _ _⟩
    | @tail b c _ hbc ih =>
      obtain ⟨a,ha,hr,hab⟩ := ih
      by_cases hb : Active H b
      · exact ⟨b,hb,hr.trans (move ha hb hab),hbc.2⟩
      exact ⟨a,ha,hr,hab.skip hb hbc.2⟩
  obtain ⟨a,ha,hr,haj⟩ := path
  exact hr.trans (move ha hj haj)

/-- A finite index for the blocks, equal exactly on linked classes. -/
def label (H : MenuSupport S) (i : S) := Fintype.equivFin (Finset S) (component H i)

theorem label_eq : label H i = label H j ↔ Linked H i j :=
  (Fintype.equivFin (Finset S)).injective.eq_iff.trans component_eq

theorem block_product {R : Type*} [CommRing R] (A : Matrix S S R)
    (h : ∀ i j, ¬Linked H i j → A i j = 0) :
    A.det = ∏ c ∈ univ.image (label H), (A.toSquareBlock (label H) c).det := by
  apply BlockTriangular.det
  exact fun i j he => h i j fun hh => he.ne' (label_eq.mpr hh)

end CQL.BlockDeterminants
