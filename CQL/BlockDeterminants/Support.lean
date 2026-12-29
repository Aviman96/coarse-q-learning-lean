module

public import CQL.BlockDeterminants.Components

/-!
# Restriction to one component

The restricted model is itself a reduced tree on the subtype of classes
in the component. Its supported menus correspond exactly to the original
menus in that component.
-/

@[expose] public section
noncomputable section
namespace CQL.BlockDeterminants
open Critical Finset Relation
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} {k : S}

abbrev Vertex (H : MenuSupport S) (k : S) := ↥(component H k)

def liftMenu (ω : Finset (Vertex H k)) := ω.map (Function.Embedding.subtype _)

@[simp] theorem lift_mem {ω : Finset (Vertex H k)} {i : Vertex H k} :
    i.val ∈ liftMenu ω ↔ i ∈ ω := by simp [liftMenu]

theorem local_menu {ω : Menu H} {i : Vertex H k} (h : i.val ∈ ω.val) :
    liftMenu (H := H) (k := k) (ω.val.subtype fun j => j ∈ component H k) = ω.val :=
  subtype_map_of_mem fun _ hj => whole_menu h
    (mem_component.mpr (reverse_link (mem_component.mp i.property))) hj

private theorem covers_local (i : Vertex H k) :
    ∃ ω : Finset (Vertex H k), liftMenu ω ∈ H.menus ∧ i ∈ ω := by
  obtain ⟨ω,hω,hi⟩ := H.covers i.val
  refine ⟨ω.subtype (fun j => j ∈ component H k),?_,mem_subtype.mpr hi⟩
  rw [local_menu (ω := ⟨ω,hω⟩) (i := i) hi]
  exact hω

def localSupport (H : MenuSupport S) (k : S) : MenuSupport (Vertex H k) where
  menus := univ.filter (fun ω => liftMenu ω ∈ H.menus)
  support_ne := by
    obtain ⟨ω,hω,_⟩ := covers_local (H := H) (k := k) ⟨k,self_component _ _⟩
    exact ⟨ω,mem_filter.mpr ⟨mem_univ _,hω⟩⟩
  menu_ne ω hω := by
    have hn := H.menu_ne _ (mem_filter.mp hω).2
    exact Finset.map_nonempty.mp hn
  covers i := by
    obtain ⟨ω,hω,hi⟩ := covers_local i
    exact ⟨ω,mem_filter.mpr ⟨mem_univ _,hω⟩,hi⟩

def original (ω : Menu (localSupport H k)) : Menu H :=
  ⟨liftMenu ω.val,(mem_filter.mp ω.property).2⟩

@[simp] theorem original_mem {ω : Menu (localSupport H k)} {i : Vertex H k} :
    i.val ∈ (original ω).val ↔ i ∈ ω.val := lift_mem

theorem original_injective : Function.Injective (original (H := H) (k := k)) :=
  fun _ _ he => Subtype.ext (Finset.map_injective (Function.Embedding.subtype _)
    (congrArg Subtype.val he))

theorem original_iff (ω : Menu H) :
    (∃ τ : Menu (localSupport H k), original τ = ω) ↔ ω.val ⊆ component H k := by
  constructor
  · rintro ⟨τ,rfl⟩ i hi
    exact τ.val.property_of_mem_map_subtype hi
  intro h
  let B := ω.val.subtype fun j => j ∈ component H k
  have he : liftMenu (H := H) (k := k) B = ω.val := subtype_map_of_mem fun j hj => h hj
  have hb : B ∈ (localSupport H k).menus :=
    mem_filter.mpr ⟨mem_univ _,he.symm ▸ ω.property⟩
  exact ⟨⟨B,hb⟩,Subtype.ext he⟩

def entryEquiv (i : Vertex H k) : Entry (localSupport H k) i ≃ Entry H i.val :=
  Equiv.ofBijective (fun ω => ⟨original ω.val,original_mem.mpr ω.property⟩) (by
    constructor
    · intro ω τ he
      exact Subtype.ext (original_injective (congrArg Subtype.val he))
    intro ω
    have h : ω.val.val ⊆ component H k := whole_menu ω.property
      (mem_component.mpr (reverse_link (mem_component.mp i.property)))
    obtain ⟨τ,hτ⟩ := (original_iff _).mpr h
    have h' : i ∈ τ.val := original_mem.mp (by rw [hτ]; exact ω.property)
    exact ⟨⟨τ,h'⟩,Subtype.ext hτ⟩)

theorem together_local {i j : Vertex H k} :
    Together (localSupport H k) i j ↔ Together H i.val j.val := by
  constructor
  · rintro ⟨ω,hi,hj⟩
    exact ⟨original ω,original_mem.mpr hi,original_mem.mpr hj⟩
  rintro ⟨ω,hi,hj⟩
  have h : ω.val ⊆ component H k := whole_menu hi
    (mem_component.mpr (reverse_link (mem_component.mp i.property)))
  obtain ⟨τ,hτ⟩ := (original_iff _).mpr h
  exact ⟨τ,original_mem.mp (by rw [hτ]; exact hi),original_mem.mp (by rw [hτ]; exact hj)⟩

theorem connected_local (H : MenuSupport S) (k : S) : GraphConnected (localSupport H k) := by
  intro i j
  have h : Linked H i.val j.val :=
    (reverse_link (mem_component.mp i.property)).trans (mem_component.mp j.property)
  suffices ∀ b : S, Linked H i.val b → ∀ hb : b ∈ component H k,
      Linked (localSupport H k) i ⟨b,hb⟩ from this j.val h j.property
  intro b hb
  induction hb with
  | refl => exact fun _ => .refl
  | @tail x y _ hxy ih =>
    intro hy
    have hx : x ∈ component H k := mem_component.mpr
      ((mem_component.mp hy).trans (linked hxy.2.symm))
    exact (ih hx).tail ⟨fun h => hxy.1 (congrArg Subtype.val h),together_local.mpr hxy.2⟩

theorem local_logit (β : Sensitivity) (v : Valuation S) (ω : Menu (localSupport H k))
    (i : Vertex H k) :
    logit β (v ∘ Subtype.val) ω.val i = logit β v (original ω).val i.val := by
  have hZ : logitDenom β v (original ω).val = logitDenom β (v ∘ Subtype.val) ω.val := by
    simp [original,liftMenu,logitDenom]
  simp only [logit,original_mem,hZ,Function.comp_apply]

end CQL.BlockDeterminants
