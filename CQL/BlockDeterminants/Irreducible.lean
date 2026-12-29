module

public import CQL.BlockDeterminants.Rows
public import Mathlib.Algebra.GroupWithZero.Associated

/-!
# Irreducibility by propagation between rows

A factor using row i forces the other factor to omit it. The two-row
identity forces that first factor to use each adjacent row too. This
criterion is stated for arbitrary fields and allows unused variables.
-/

@[expose] public section
noncomputable section
namespace CQL.BlockDeterminants
open MvPolynomial Finset Matrix
variable {S I K : Type*} [DecidableEq S] [Fintype S] [Field K]
    {r : I → S} {A : Matrix S S (MvPolynomial I K)}

/-- There must be a nonzero diagonal entry. Reachability is required only
between nonzero rows, with each step using nonzero entries in both directions. -/
theorem RowForms.irreducible (h : RowForms r A) (hn : ∃ i, A i i ≠ 0)
    (hc : ∀ i j, (∃ k, A i k ≠ 0) → (∃ k, A j k ≠ 0) →
      Relation.ReflTransGen (fun a b => a ≠ b ∧ A a b ≠ 0 ∧ A b a ≠ 0) i j) :
    Irreducible (1 - A).det := by
  constructor
  · intro hu
    obtain ⟨i,hi⟩ := hn
    have hz : rowDegree r i (1 - A).det = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit (hu.map (dilate r i))
    exact one_ne_zero ((h.degree_one hi).symm.trans hz)
  intro p q he
  by_contra! hnu
  obtain ⟨i,hi⟩ := nonconstant_factor h.origin he hnu.1
  obtain ⟨j,hj⟩ := nonconstant_factor h.origin (he.trans (mul_comm p q)) hnu.2
  have hd : (1 - A).det ≠ 0 := by
    intro hz
    have he' := h.origin
    rw [hz,map_zero] at he'
    exact zero_ne_one he'
  have hpq := mul_ne_zero_iff.mp (he ▸ hd : p*q ≠ 0)
  have heq (k) : rowDegree r k (1 - A).det = rowDegree r k p + rowDegree r k q := by
    rw [he,rowDegree_mul _ _ hpq.1 hpq.2]
  have excl (k) (hk : rowDegree r k p ≠ 0) : rowDegree r k q = 0 := by
    have ht := h.affine k
    rw [heq] at ht
    omega
  have hi' : ∃ k, A i k ≠ 0 := by
    by_contra! hn
    have hz := h.degree_zero hn
    rw [heq] at hz
    omega
  have hj' : ∃ k, A j k ≠ 0 := by
    by_contra! hn
    have hz := h.degree_zero hn
    rw [heq] at hz
    omega
  apply hj
  apply excl
  have he' := hc i j hi' hj'
  clear hj hj'
  induction he' with
  | refl => exact hi
  | @tail a b _ hab ih =>
    intro h₀
    have hh := split_pair h.origin he hab.1 (excl a ih) h₀
    rw [h.two_rows hab.1,h.one_row,h.one_row,sub_eq_self] at hh
    exact mul_ne_zero hab.2.1 hab.2.2 hh

theorem RowForms.coprime_principal (h : RowForms r A) (hir : Irreducible (1 - A).det)
    {i : S} (hi : A i i ≠ 0) :
    IsRelPrime (1 - A).det (keep r (univ.erase i) (1 - A).det) := by
  let q := keep r (univ.erase i) (1 - A).det
  have hq : q ≠ 0 := by
    intro hz
    have he := congrArg (keep r ∅) hz
    simp only [q,keep_keep,empty_inter,h.origin,map_zero] at he
    exact one_ne_zero he
  have h₀ : rowDegree r i q = 0 := by
    rw [zero_degree_iff]
    simp [q,keep_keep]
  apply hir.isRelPrime_iff_not_dvd.mpr
  rintro ⟨u,hu⟩
  have hm : (1 - A).det * u ≠ 0 := hu ▸ hq
  have hp := mul_ne_zero_iff.mp hm
  change q = _ at hu
  rw [hu,rowDegree_mul _ _ hp.1 hp.2,h.degree_one hi] at h₀
  omega

end CQL.BlockDeterminants
