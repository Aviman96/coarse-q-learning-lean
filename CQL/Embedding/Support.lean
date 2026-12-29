module

public import CQL.Examples.RobustTree
public import CQL.Core.ParameterSpace
import Mathlib.Tactic.Positivity

/-!
# A fixed support with isolated additional classes

December 24, Corollary E.3, lines 5521–5534. Every mass and every incidence
payoff is a coordinate of the full fixed-support parameter space. Restriction
conditions on the occurrence of one of the original three rows.
-/

@[expose] public section
noncomputable section

namespace CQL.Embedding
open Cycling Cycling.Robust

abbrev Labels (k : ℕ) := Classes ⊕ Fin k

theorem card_labels (k : ℕ) : Fintype.card (Labels k) = 3 + k := by
  simp [Labels, Classes]

theorem card_labels_sub (n : ℕ) (hn : 3 ≤ n) : Fintype.card (Labels (n - 3)) = n :=
  (card_labels _).trans (Nat.add_sub_of_le hn)

variable {k : ℕ}

def original (k : ℕ) : Classes ↪ Labels k := Function.Embedding.inl

@[simp] theorem original_apply (s : Classes) : original k s = Sum.inl s := rfl

@[simp] theorem mem_original (s : Classes) (ω : Finset Classes) :
    Sum.inl s ∈ ω.map (original k) ↔ s ∈ ω :=
  Finset.mem_map' (original k)

@[simp] theorem notMem_original (j : Fin k) (ω : Finset Classes) :
    Sum.inr j ∉ ω.map (original k) := by
  simp [Finset.mem_map]

def rows (k : ℕ) : Menu support ⊕ Fin k ↪ Finset (Labels k) where
  toFun := Sum.elim (fun ω => ω.val.map (original k)) (fun j => {Sum.inr j})
  inj' := by
    rintro (ω | i) (ν | j) h
    · exact congrArg Sum.inl (Subtype.ext (Finset.map_injective (original k) h))
    · change ω.val.map (original k) = {Sum.inr j} at h
      exact absurd (h.symm ▸ Finset.mem_singleton_self _) (notMem_original j ω.val)
    · change {Sum.inr i} = ν.val.map (original k) at h
      exact absurd (h ▸ Finset.mem_singleton_self _) (notMem_original i ν.val)
    · simpa using h

def fixed (k : ℕ) : MenuSupport (Labels k) where
  menus := Finset.univ.map (rows k)
  support_ne := ⟨_, Finset.mem_map.mpr ⟨Sum.inl rowAB, Finset.mem_univ _, rfl⟩⟩
  menu_ne := by
    intro m hm
    obtain ⟨ω | j, _, rfl⟩ := Finset.mem_map.mp hm
    · exact (support.menu_ne ω.val ω.property).map
    · exact Finset.singleton_nonempty _
  covers := by
    rintro (s | j)
    · obtain ⟨ω,hω,hs⟩ := support.covers s
      exact ⟨_, Finset.mem_map.mpr ⟨Sum.inl ⟨ω,hω⟩, Finset.mem_univ _, rfl⟩,
        (mem_original s ω).mpr hs⟩
    · exact ⟨_, Finset.mem_map.mpr ⟨Sum.inr j, Finset.mem_univ _, rfl⟩,
        Finset.mem_singleton_self _⟩

def rowEquiv (k : ℕ) : Menu support ⊕ Fin k ≃ Menu (fixed k) :=
  Equiv.ofBijective
    (fun m => ⟨rows k m, Finset.mem_map.mpr ⟨m, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => (rows k).injective (congrArg Subtype.val h), by
      rintro ⟨m,hm⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hm
      exact ⟨i,rfl⟩⟩

def leftRow (k : ℕ) (ω : Menu support) : Menu (fixed k) := rowEquiv k (.inl ω)
def solo (j : Fin k) : Menu (fixed k) := rowEquiv k (.inr j)

@[simp] theorem leftRow_val (ω : Menu support) :
    (leftRow k ω).val = ω.val.map (original k) := rfl

@[simp] theorem solo_val (j : Fin k) :
    (solo j).val = {Sum.inr j} := rfl

theorem split_sum (f : Menu (fixed k) → ℝ) :
    ∑ m, f m = (∑ ω, f (leftRow k ω)) + ∑ j, f (solo j) := by
  rw [← (rowEquiv k).sum_comp f, Fintype.sum_sum_type]
  rfl

def leftCell (k : ℕ) (i : Incidence support) : Incidence (fixed k) :=
  ⟨leftRow k i.1, Sum.inl i.2.val, (mem_original _ _).mpr i.2.property⟩

def soloCell (j : Fin k) : Incidence (fixed k) :=
  ⟨solo j, Sum.inr j, Finset.mem_singleton_self _⟩

abbrev Table (k : ℕ) := Parameters (fixed k)

def enlarged (p : Table k) : ReducedTree (Labels k) := ⟨fixed k, p⟩

def mass (p : Table k) : ℝ := ∑ ω, p.mass (leftRow k ω)
def weight (p : Table k) (j : Fin k) : ℝ := p.mass (solo j)
def prize (p : Table k) (j : Fin k) : ℝ := p.payoff (soloCell j)

theorem weight_pos (p : Table k) (j : Fin k) : 0 < weight p j := p.mass_pos _

theorem mass_pos (p : Table k) : 0 < mass p :=
  Finset.sum_pos (fun _ _ => p.mass_pos _) ⟨rowAB, Finset.mem_univ _⟩

theorem mass_add_weights (p : Table k) : mass p + ∑ j, weight p j = 1 :=
  (split_sum p.mass).symm.trans p.sum_mass

theorem mass_zero_extra (p : Table 0) : mass p = 1 := by
  simpa using mass_add_weights p

/-- The conditional three-menu economy, retaining all five payoffs. -/
def core (p : Table k) : Θ :=
  (⟨fun ω => p.mass (leftRow k ω) / mass p, fun _ => div_pos (p.mass_pos _) (mass_pos p),
    by rw [← Finset.sum_div]; exact div_self (mass_pos p).ne'⟩, p.payoff ∘ leftCell k)

theorem mass_leftRow (p : Table k) (ω : Menu support) :
    p.mass (leftRow k ω) = mass p * (core p).1.val ω :=
  (mul_div_cancel₀ _ (mass_pos p).ne').symm

theorem continuous_mass (m : Menu (fixed k)) : Continuous fun p : Table k => p.mass m :=
  (continuous_apply m).comp
    (continuous_subtype_val.comp (parametersHomeomorphProd (fixed k)).continuous.fst)

theorem continuous_core : Continuous (core (k := k)) := by
  have hc : Continuous (mass (k := k)) :=
    continuous_finsetSum _ fun ω _ => continuous_mass (leftRow k ω)
  refine Continuous.prodMk (Continuous.subtype_mk (continuous_pi fun ω =>
    (continuous_mass (leftRow k ω)).div hc fun p => (mass_pos p).ne') _) ?_
  exact continuous_pi fun i =>
    (continuous_apply (leftCell k i)).comp (parametersHomeomorphProd (fixed k)).continuous.snd

/-- Every conditional table and every feasible choice of the other masses
and rewards occur, even if some of the rewards coincide. -/
theorem exists_extension (θ : Θ) (h : ℝ) (a b : Fin k → ℝ) (hh : 0 < h)
    (ha : ∀ j, 0 < a j) (hs : h + ∑ j, a j = 1) :
    ∃ p : Table k, core p = θ ∧ mass p = h ∧ weight p = a ∧ prize p = b := by
  let m := fun ω => Sum.elim (fun i => h * θ.1.val i) a ((rowEquiv k).symm ω)
  have ml (ω : Menu support) : m (leftRow k ω) = h * θ.1.val ω := by simp [m, leftRow]
  have mr (j : Fin k) : m (solo j) = a j := by simp [m, solo]
  have hm : ∑ ω, m (leftRow k ω) = h := by
    simp_rw [ml, ← Finset.mul_sum, θ.1.property.2, mul_one]
  let p : Table k := {
    mass := m
    mass_pos := by
      intro ω
      obtain ⟨i | j,rfl⟩ := (rowEquiv k).surjective ω
      · exact (ml i).symm ▸ mul_pos hh (θ.1.property.1 i)
      · exact (mr j).symm ▸ ha j
    sum_mass := by rw [split_sum, hm]; simp_rw [mr]; exact hs
    payoff := fun i => Sum.elim (fun s =>
      Sum.elim (fun ω : Menu support => payoff0 θ.tree ω.val s) (fun _ => 0)
        ((rowEquiv k).symm i.1)) b i.2.val }
  have hp : mass p = h := hm
  refine ⟨p, Prod.ext (Subtype.ext ?_) ?_, hp, funext mr, rfl⟩
  · funext ω
    change m (leftRow k ω) / mass p = θ.1.val ω
    rw [ml, hp, mul_div_cancel_left₀ _ hh.ne']
  · funext i
    change Sum.elim (fun ω : Menu support => payoff0 θ.tree ω.val i.2.val)
      (fun _ => 0) ((rowEquiv k).symm (rowEquiv k (.inl i.1))) = θ.2 i
    rw [Equiv.symm_apply_apply, Sum.elim_inl, payoff0_of_mem θ.tree i.1.property i.2.property]
    rfl

theorem core_surjective : Function.Surjective (core (k := k)) := by
  intro θ
  let h := ((k : ℝ) + 1)⁻¹
  have hh : 0 < h := inv_pos.mpr (by positivity)
  have ht : h + ∑ _j : Fin k, h = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [add_comm, ← add_one_mul]
    exact mul_inv_cancel₀ (by positivity)
  obtain ⟨p, hp, _⟩ := exists_extension θ h (fun _ : Fin k => h) 0 hh (fun _ => hh) ht
  exact ⟨p,hp⟩

theorem open_family (k : ℕ) {U : Set Θ} (hU : IsOpen U) (hp : plus ∈ U) :
    IsOpen ((core (k := k)) ⁻¹' U) ∧ ((core (k := k)) ⁻¹' U).Nonempty :=
  ⟨hU.preimage continuous_core, (Set.Nonempty.preimage ⟨plus,hp⟩ (core_surjective (k := k)))⟩

end CQL.Embedding
