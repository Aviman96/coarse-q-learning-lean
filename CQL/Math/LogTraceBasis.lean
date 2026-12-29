module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# A single transcendental coordinate in a finitely generated field

This is part of the alternative differential-algebra argument for
December B.1(i), in Step 3 of the all-trees source note. The chosen
element need not be among any previously specified field generators.
-/

namespace CQL.ExpTangent.LogTrace

open IntermediateField

private theorem finite_over_intermediate {C K : Type*} [Field C] [Field K] [Algebra C K]
    (hfg : (⊤ : IntermediateField C K).FG) (E : IntermediateField C K)
    (halg : Algebra.IsAlgebraic E K) : FiniteDimensional E K := by
  obtain ⟨s, hs⟩ := hfg
  have he : adjoin E (s : Set K) = ⊤ := adjoin_eq_top_of_adjoin_eq_top C hs
  have hf : FiniteDimensional E (adjoin E (s : Set K)) :=
    finiteDimensional_adjoin fun x _ ↦ (halg.1 x).isIntegral
  rw [he] at hf
  exact FiniteDimensional.of_surjective topEquiv.toLinearMap topEquiv.surjective

/-- Extend `t` to a transcendence basis over `C`. The remaining elements generate
a field `F` such that `t` is transcendental over `F` and `K` is finite over `F(t)`. -/
public theorem exists_finite_simple_base {C K : Type*} [Field C] [Field K] [Algebra C K]
    (hfg : (⊤ : IntermediateField C K).FG) {t : K} (ht : Transcendental C t) :
    ∃ F : IntermediateField C K, Transcendental F t ∧ FiniteDimensional F⟮t⟯ K := by
  have hind : AlgebraicIndepOn C id {t} :=
    (algebraicIndependent_singleton_iff (⟨t, rfl⟩ : ({t} : Set K))).mpr ht
  obtain ⟨s, hts, hs⟩ := exists_isTranscendenceBasis_superset hind
  let j : s := ⟨t, hts rfl⟩
  let r : Set K := Subtype.val '' ({j}ᶜ : Set s)
  refine ⟨adjoin C r, ?_, ?_⟩
  · apply IntermediateField.transcendental_adjoin_iff.mpr
    exact hs.1.transcendental_adjoin (i := j) (s := {j}ᶜ) (by simp)
  · have hset : r ∪ {t} = Set.range (Subtype.val : s → K) := by
      have htj : ({t} : Set K) = Subtype.val '' ({j} : Set s) :=
        (Set.image_singleton : Subtype.val '' ({j} : Set s) = {j.val}).symm
      unfold r
      rw [htj, ← Set.image_union, Set.compl_union_self, Set.image_univ]
    have hbase : (adjoin (adjoin C r) ({t} : Set K)).restrictScalars C =
        adjoin C (Set.range (Subtype.val : s → K)) := by
      rw [adjoin_adjoin_left, hset]
    change FiniteDimensional ((adjoin (adjoin C r) ({t} : Set K)).restrictScalars C) K
    rw [hbase]
    exact finite_over_intermediate hfg _ hs.isAlgebraic_field

end CQL.ExpTangent.LogTrace
