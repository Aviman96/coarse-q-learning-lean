module

public import CQL.Projection.Powers

/-!
# Reduction modulo coordinate-leading equations

If the power of order d+1 of each coordinate agrees on a sample
with a polynomial of degree at most d, reducing any excessive power
decreases total weight strictly.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open CQL.Orientation Set Submodule

variable {ι J : Type*} [Fintype ι] {d : ℕ}

def box (x : J → Space ι) (d : ℕ) : Submodule ℝ (J → ℝ) :=
  span ℝ (range (fun q : ι → Fin (d+1) => fun j => monomial (fun i => (q i).val) (x j)))

theorem in_box (x : J → Space ι) (p : ι → ℕ) (h : ∀ i, p i ≤ d) :
    (fun j => monomial p (x j)) ∈ box x d :=
  subset_span ⟨fun i => ⟨p i,Nat.lt_succ_of_le (h i)⟩,rfl⟩

theorem mul_restriction (x : J → Space ι) {f : Space ι → ℝ} (hf : Degree d f)
    (M : Submodule ℝ (J → ℝ)) (p : ι → ℕ)
    (h : ∀ q : ι → ℕ, weight q ≤ weight p + d → (fun j => monomial q (x j)) ∈ M) :
    (fun j => monomial p (x j) * f (x j)) ∈ M := by
  induction hf with
  | mono q hq =>
    simp only [← monomial_add]
    exact h _ ((weight_add p q).trans_le (Nat.add_le_add_left hq _))
  | add _ _ h k =>
    simp only [mul_add]
    exact M.add_mem h k
  | scale c _ ih =>
    simp only [mul_left_comm _ c]
    exact M.smul_mem c ih

theorem reduce_powers (x : J → Space ι)
    (h : ∀ i : ι, ∃ f : Space ι → ℝ, Degree d f ∧ ∀ j, (x j i)^(d+1) = f (x j)) :
    ∀ p : ι → ℕ, (fun j => monomial p (x j)) ∈ box x d := by
  classical
  suffices hh : ∀ n : ℕ, ∀ p : ι → ℕ, weight p = n →
      (fun j => monomial p (x j)) ∈ box x d from fun p => hh _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hp
    by_cases hsmall : ∀ i, p i ≤ d
    · exact in_box x p hsmall
    push Not at hsmall
    obtain ⟨i,hi⟩ := hsmall
    let m : ι → ℕ := Pi.single i (d+1)
    have hmp : m ≤ p := by
      intro k
      by_cases he : k = i
      · subst k
        simpa [m] using Nat.succ_le_of_lt hi
      · simp [m, Pi.single_eq_of_ne he]
    let r := p - m
    have hr : r + m = p := funext fun k => Nat.sub_add_cancel (hmp k)
    have hdeg : weight r + (d+1) = n := by
      rw [← weight_single i (d+1)]
      exact (weight_add r m).symm.trans ((congrArg weight hr).trans hp)
    obtain ⟨f,hf,he⟩ := h i
    have e (j : J) : monomial p (x j) = monomial r (x j) * f (x j) := by
      exact (congrArg (fun q => monomial q (x j)) hr.symm).trans
        ((monomial_add r m _).trans (congrArg (monomial r (x j) * ·)
          ((monomial_single i _ _).trans (he j))))
    simp only [e]
    apply mul_restriction x hf (box x d) r
    intro q hq
    exact ih _ (by omega : weight q < n) q rfl

theorem restrict_degree (x : J → Space ι)
    (h : ∀ i : ι, ∃ f : Space ι → ℝ, Degree d f ∧ ∀ j, (x j i)^(d+1) = f (x j))
    {n : ℕ} {f : Space ι → ℝ} (hf : Degree n f) : (fun j => f (x j)) ∈ box x d := by
  induction hf with
  | mono p _ => exact reduce_powers x h p
  | add _ _ k l => exact (box x d).add_mem k l
  | scale c _ k => exact (box x d).smul_mem c k

end CQL.Projection
