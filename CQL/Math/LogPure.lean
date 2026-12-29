module

public import CQL.Math.LogMinimal
public import CQL.Math.LogTraceContract

/-!
# Elimination of the exact differential

The constant relation expresses the differential of a linear combination
of the primitives as a logarithmic differential. If this element were
nonconstant, taking it as the transcendental test element would force
its coefficient (one) to be zero.
-/

@[expose] public section
noncomputable section
namespace CQL.ExpTangent
variable {K : Type} [Field K] [CharZero K] {ι : Type*} [Fintype ι]
  (D : Derivation ℚ K K) (x z : ι → K)

theorem exact_differential {c : ι → constants D}
    (hr : IsRelation (constants D) x z (fun i => (c i : K)))
    (δ : Derivation (constants D) K K) :
    δ (∑ i, (c i : K) * x i) = ∑ i, (c i : K) * (δ (z i) / z i) := by
  have he := hr δ
  simp only [logD,mul_sub,Finset.sum_sub_distrib,sub_eq_zero] at he
  have hδ (a : constants D) : δ (a : K) = 0 := δ.map_algebraMap a
  rw [map_sum,he]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [δ.leibniz,hδ,smul_zero,add_zero,smul_eq_mul]

theorem pure_log_relation [Nonempty ι]
    (ht : LogarithmicRelation ι) (hfg : (⊤ : IntermediateField (constants D) K).FG)
    (hf : FiniteDimensional (IntermediateField.adjoin (constants D) (Set.range z)) K)
    (hi : LinearIndependent ℤ (fun i => D (x i))) (hnz : ∀ i, z i ≠ 0)
    (hd : ∀ i, D (z i) = z i * D (x i)) :
    ∃ c : ι → constants D, c ≠ 0 ∧ ∀ δ : Derivation (constants D) K K,
      ∑ i, (c i : K) * (δ (z i) / z i) = 0 := by
  obtain ⟨c,hc,hr⟩ := minimal_relation D x z hnz hd (form_relation D x z hf hi hnz hd)
  let w := ∑ i, (c i : K) * x i
  have hw : w ∈ constants D := by
    rw [mem_constants]
    by_contra hn
    obtain ⟨_,h1,_⟩ := ht K (constants D) w 1 c z hfg
      (transcendental_of_nonzero D hn) hnz (by
        intro δ
        rw [Subfield.coe_one,one_mul]
        exact exact_differential D x z hr δ)
    exact one_ne_zero h1
  refine ⟨c,hc,fun δ => ?_⟩
  rw [← exact_differential D x z hr δ]
  exact δ.map_algebraMap (⟨w,hw⟩ : constants D)

end CQL.ExpTangent
