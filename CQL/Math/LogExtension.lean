module

public import CQL.Math.LogSelection

/-!
# Finite extension after reduction to independent coordinates

The base at the first algebraicity hypothesis is the subfield generated
by the original constants and the *whole* exponential tuple. The final
base uses the full field of constants and just the selected coordinates.
-/

@[expose] public section
noncomputable section
namespace CQL.ExpTangent
open Set IntermediateField

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
variable {B : Set K} {x z : ι → K}

omit [Fintype ι] in
theorem generate_of_contains {A : Type*} [Field A] [Algebra A K]
    (hgen : Subfield.closure (B ∪ range x ∪ range z) = ⊤)
    (Q : IntermediateField A K)
    (hb : ∀ a ∈ B, a ∈ Q) (hx : ∀ i, x i ∈ Q) (hz : ∀ i, z i ∈ Q) :
    Q = ⊤ := by
  have h : Subfield.closure (B ∪ range x ∪ range z) ≤ Q.toSubfield := by
    apply Subfield.closure_le.mpr
    rintro a ((ha|⟨i,rfl⟩)|⟨i,rfl⟩)
    · exact hb a ha
    · exact hx i
    · exact hz i
  exact top_unique fun a _ => h (hgen.symm ▸ (Subfield.mem_top a))

theorem algebraic_upward {A : Type*} [Field A] [Algebra A K]
    {P : Subfield K} {Q : IntermediateField A K} (h : P ≤ Q.toSubfield)
    {w : K} (hw : IsAlgebraic P w) : IsAlgebraic Q w := by
  let _ : Algebra P Q := (Subfield.inclusion h).toAlgebra
  have : IsScalarTower P Q K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hw.tower_top Q

theorem finite_over_exp {C : Subfield K} (P : IntermediateField C K)
    (hgen : Subfield.closure (B ∪ range x ∪ range z) = ⊤) (hb : ∀ a ∈ B, a ∈ C)
    (hu : ∀ i, IsAlgebraic (Subfield.closure (B ∪ range z)) (x i))
    (hz : ∀ i, IsAlgebraic P (z i)) :
    FiniteDimensional P K := by
  let Q := adjoin P (range z)
  have he (a : K) (ha : a ∈ B) : a ∈ Q :=
    Q.algebraMap_mem (⟨_,P.algebraMap_mem (⟨a,hb a ha⟩ : C)⟩ : P)
  have hez (i : ι) : z i ∈ Q := mem_adjoin_of_mem P (mem_range_self i)
  have hl : Subfield.closure (B ∪ range z) ≤ Q.toSubfield := by
    apply Subfield.closure_le.mpr
    rintro a (ha|⟨i,rfl⟩)
    · exact he a ha
    · exact hez i
  have hadj : adjoin Q (range x) = ⊤ :=
    generate_of_contains hgen _ (fun a ha => (adjoin Q (range x)).algebraMap_mem ⟨a,he a ha⟩)
      (fun i => mem_adjoin_of_mem _ (mem_range_self i))
      (fun i => (adjoin Q (range x)).algebraMap_mem ⟨_,hez i⟩)
  have : FiniteDimensional P Q := finiteDimensional_adjoin (by
    rintro _ ⟨i,rfl⟩
    exact (hz i).isIntegral)
  have hp : FiniteDimensional Q (adjoin Q (range x)) := finiteDimensional_adjoin (by
    rintro _ ⟨i,rfl⟩
    exact (algebraic_upward hl (hu i)).isIntegral)
  rw [hadj] at hp
  have : FiniteDimensional Q K :=
    Module.Finite.of_surjective (topEquiv (F := Q) (E := K)).toLinearMap topEquiv.surjective
  exact FiniteDimensional.trans P Q K

variable [CharZero K] (D : Derivation ℚ K K)

theorem fg_constants (hgen : Subfield.closure (B ∪ range x ∪ range z) = ⊤)
    (hb : ∀ a ∈ B, D a = 0) : (⊤ : IntermediateField (constants D) K).FG := by
  let Q := adjoin (constants D) (range x ∪ range z)
  have he : Q = ⊤ := generate_of_contains hgen Q
    (fun a ha => Q.algebraMap_mem ⟨a,hb a ha⟩)
    (fun i => mem_adjoin_of_mem _ (Or.inl (mem_range_self i)))
    (fun i => mem_adjoin_of_mem _ (Or.inr (mem_range_self i)))
  exact he ▸ fg_adjoin_of_finite (F := ↥(constants D)) ((finite_range x).union (finite_range z))

theorem reduction (hgen : Subfield.closure (B ∪ range x ∪ range z) = ⊤)
    (hb : ∀ a ∈ B, D a = 0) (hn : ∃ i, D (x i) ≠ 0)
    (hnz : ∀ i, z i ≠ 0) (hd : ∀ i, D (z i) = z i * D (x i))
    (hu : ∀ i, IsAlgebraic (Subfield.closure (B ∪ range z)) (x i)) :
    ∃ s : Set ι, s.Nonempty ∧ LinearIndependent ℤ (fun j : s => D (x j)) ∧
      FiniteDimensional (adjoin (constants D) (range fun j : s => z j)) K := by
  obtain ⟨s,hne,hlin,hz⟩ := independent_selection D hn hnz hd
  refine ⟨s,hne,hlin,?_⟩
  rw [← Set.image_eq_range]
  exact finite_over_exp _ hgen (fun _ ha => hb _ ha) hu hz

end CQL.ExpTangent
