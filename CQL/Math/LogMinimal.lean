module

public import CQL.Math.LogFormRelation
public import CQL.Math.LogDifferentiation

/-!
# Descent of a minimal logarithmic relation to constants

Normalize one nonzero entry to one. Differentiating kills it without
enlarging the support. Minimality forces every normalized entry to be a
constant of the given derivation.
-/

@[expose] public section
noncomputable section
namespace CQL.ExpTangent
variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι]
  (D : Derivation ℚ K K) (x z : ι → K)

theorem minimal_relation
    (hnz : ∀ i, z i ≠ 0) (hd : ∀ i, D (z i) = z i * D (x i))
    (h : ∃ c : ι → K, c ≠ 0 ∧ IsRelation (constants D) x z c) :
    ∃ c : ι → constants D, c ≠ 0 ∧ IsRelation (constants D) x z (fun i => (c i : K)) := by
  classical
  let supp (c : ι → K) := Finset.univ.filter (fun i => c i ≠ 0)
  let P (n : ℕ) := ∃ c : ι → K, c ≠ 0 ∧ IsRelation (constants D) x z c ∧ (supp c).card = n
  have hex : ∃ n, P n := by
    obtain ⟨c,hc,hr⟩ := h
    exact ⟨_,c,hc,hr,rfl⟩
  obtain ⟨c,hc,hr,hcard⟩ := Nat.find_spec hex
  obtain ⟨j,hj⟩ : ∃ j, c j ≠ 0 := Function.ne_iff.mp hc
  let a (i : ι) := (c j)⁻¹ * c i
  have ha : IsRelation (constants D) x z a := IsRelation.smul x z hr _
  have haj : a j = 1 := inv_mul_cancel₀ hj
  let d (i : ι) := D (a i)
  have he : IsRelation (constants D) x z d :=
    IsRelation.derivative (overConstants D) x z ha hnz hd
  have hz : d = 0 := by
    by_contra hn
    have hl : supp d ⊂ supp c := by
      constructor
      · intro i
        simp only [supp,Finset.mem_filter,Finset.mem_univ,true_and]
        intro hi hc0
        apply hi
        simp [d,a,hc0]
      · intro hle
        have hmem : j ∈ supp d := hle (by simp [supp,hj])
        simp [supp,d,haj,D.map_one_eq_zero] at hmem
    have hle := Nat.find_min' hex (show P (supp d).card from ⟨d,hn,he,rfl⟩)
    rw [← hcard] at hle
    exact (not_lt.mpr hle) (Finset.card_lt_card hl)
  let b (i : ι) : constants D := ⟨a i,congrFun hz i⟩
  refine ⟨b,?_,ha⟩
  intro hb
  have hzero : a j = 0 := congrArg Subtype.val (congrFun hb j)
  exact one_ne_zero (haj.symm.trans hzero)

end CQL.ExpTangent
