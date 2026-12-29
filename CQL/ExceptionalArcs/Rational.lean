module

public import CQL.ExceptionalArcs.Weights
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Rational functions on the positive weight orthant

The same two polynomials work at every positive weight vector. Their
coefficients lie in the prescribed subfield. We keep functions defined
everywhere and impose both the formula and nonvanishing only on the orthant.
-/

@[expose] public section
noncomputable section
namespace CQL.ExceptionalArcs
open MvPolynomial
variable {S : Type*} {K : Subfield ℝ}

def WeightQuotient (K : Subfield ℝ) (f : Valuation S → ℝ) : Prop :=
  ∃ p q : MvPolynomial S K, ∀ z : Valuation S, (∀ i, 0 < z i) →
    aeval z q ≠ 0 ∧ f z = aeval z p / aeval z q

namespace WeightQuotient
variable {f g : Valuation S → ℝ}

theorem const {x : ℝ} (hx : x ∈ K) : WeightQuotient (S := S) K (fun _ => x) := by
  refine ⟨C (⟨x,hx⟩ : K),1,fun z _ => ?_⟩
  rw [map_one,aeval_C,div_one]
  exact ⟨one_ne_zero,rfl⟩

theorem coord (i : S) : WeightQuotient K (fun z : Valuation S => z i) := by
  refine ⟨X i,1,fun z _ => ?_⟩
  rw [map_one,aeval_X,div_one]
  exact ⟨one_ne_zero,rfl⟩

theorem add (hf : WeightQuotient K f) (hg : WeightQuotient K g) :
    WeightQuotient K (fun z => f z + g z) := by
  obtain ⟨p,q,hp⟩ := hf
  obtain ⟨r,s,hr⟩ := hg
  refine ⟨p * s + q * r,q * s,fun z hz => ?_⟩
  obtain ⟨hq,hf⟩ := hp z hz
  obtain ⟨hs,hg⟩ := hr z hz
  dsimp only
  rw [map_add,map_mul,map_mul,map_mul,hf,hg]
  exact ⟨mul_ne_zero hq hs,div_add_div _ _ hq hs⟩

theorem mul (hf : WeightQuotient K f) (hg : WeightQuotient K g) :
    WeightQuotient K (fun z => f z * g z) := by
  obtain ⟨p,q,hp⟩ := hf
  obtain ⟨r,s,hr⟩ := hg
  refine ⟨p * r,q * s,fun z hz => ?_⟩
  obtain ⟨hq,hf⟩ := hp z hz
  obtain ⟨hs,hg⟩ := hr z hz
  dsimp only
  rw [map_mul,map_mul,hf,hg]
  exact ⟨mul_ne_zero hq hs,div_mul_div_comm _ _ _ _⟩

theorem neg (hf : WeightQuotient K f) : WeightQuotient K (fun z => -f z) := by
  obtain ⟨p,q,hp⟩ := hf
  refine ⟨-p,q,fun z hz => ?_⟩
  dsimp only
  rw [map_neg,neg_div,(hp z hz).2]
  exact ⟨(hp z hz).1,rfl⟩

theorem sub (hf : WeightQuotient K f) (hg : WeightQuotient K g) :
    WeightQuotient K (fun z => f z - g z) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem inv (hf : WeightQuotient K f) (hne : ∀ z, (∀ i, 0 < z i) → f z ≠ 0) :
    WeightQuotient K (fun z => (f z)⁻¹) := by
  obtain ⟨p,q,hp⟩ := hf
  refine ⟨q,p,fun z hz => ?_⟩
  have hn := hne z hz
  dsimp only
  rw [(hp z hz).2] at hn ⊢
  exact ⟨(div_ne_zero_iff.mp hn).1,inv_div _ _⟩

theorem div (hf : WeightQuotient K f) (hg : WeightQuotient K g)
    (hne : ∀ z, (∀ i, 0 < z i) → g z ≠ 0) :
    WeightQuotient K (fun z => f z / g z) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hne)

theorem sum {ι : Type*} (s : Finset ι) {a : Valuation S → ι → ℝ}
    (h : ∀ i ∈ s, WeightQuotient K (fun z => a z i)) :
    WeightQuotient K (fun z => ∑ i ∈ s, a z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (S := S) K.zero_mem)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem congr (hg : WeightQuotient K g)
    (he : ∀ z, (∀ i, 0 < z i) → f z = g z) : WeightQuotient K f := by
  obtain ⟨p,q,hp⟩ := hg
  exact ⟨p,q,fun z hz => ⟨(hp z hz).1,(he z hz).trans (hp z hz).2⟩⟩

end WeightQuotient

def rationalRing (S : Type*) (K : Subfield ℝ) : Subring (Valuation S → ℝ) where
  carrier := {f | WeightQuotient K f}
  zero_mem' := WeightQuotient.const K.zero_mem
  one_mem' := WeightQuotient.const K.one_mem
  add_mem' := fun hf hg => WeightQuotient.add hf hg
  neg_mem' := fun hf => WeightQuotient.neg hf
  mul_mem' := fun hf hg => WeightQuotient.mul hf hg

def specialize (K : Subfield ℝ) (z : Valuation S) : rationalRing S K →+* ℝ :=
  (Pi.evalRingHom (fun _ => ℝ) z).comp (rationalRing S K).subtype

end CQL.ExceptionalArcs
