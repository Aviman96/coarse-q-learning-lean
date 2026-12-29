module

public import CQL.Saddle.Spectrum
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Real sign of the product after deleting the simple zero

The remaining root product is real, including algebraic
multiplicities, independently of any chosen ordering of roots.
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open Filter Polynomial
open scoped Topology ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem conjugate_roots (p : ℝ[X]) :
    (p.aroots ℂ).map (fun z => conj z) = p.aroots ℂ := by
  let f : ℂ →+* ℂ := (starRingEnd ℂ)
  have e : f.comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
    apply RingHom.ext
    intro x
    simp [f]
  have h := map_roots_le_of_injective (p.map (algebraMap ℝ ℂ)) f.injective
  rw [Polynomial.map_map,e] at h
  exact Multiset.eq_of_le_of_card_le h (by simp)

theorem conjugate_erase (p : ℝ[X]) (h : 0 ∈ p.aroots ℂ) :
    ((p.aroots ℂ).erase 0).map (fun z => conj z) = (p.aroots ℂ).erase 0 := by
  apply (Multiset.cons_inj_right (0:ℂ)).mp
  have he := congrArg (Multiset.map (fun z : ℂ => conj z)) (Multiset.cons_erase h)
  simp only [Multiset.map_cons,map_zero,conjugate_roots] at he
  exact he.trans (Multiset.cons_erase h).symm

theorem erased_nonzero {r : Multiset ℂ} (h : SimpleCenter r) :
    0 ∉ r.erase 0 := by
  rw [← Multiset.count_eq_zero,Multiset.count_erase_self,h.1]

theorem real_product (p : ℝ[X]) (h : SimpleCenter (p.aroots ℂ)) :
    ((p.aroots ℂ).erase 0).prod.re ≠ 0 := by
  have hm : 0 ∈ p.aroots ℂ := by
    by_contra hn
    exact one_ne_zero (h.1.symm.trans (Multiset.count_eq_zero.mpr hn))
  have he : conj ((p.aroots ℂ).erase 0).prod = ((p.aroots ℂ).erase 0).prod := by
    rw [map_multiset_prod]
    exact congrArg Multiset.prod (conjugate_erase p hm)
  exact fun hr => Multiset.prod_ne_zero (erased_nonzero h)
    (Complex.ext hr (Complex.conj_eq_iff_im.mp he))

end CQL.Saddle
