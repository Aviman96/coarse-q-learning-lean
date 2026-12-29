module

public import CQL.Math.LogDerivationSpace
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# A nonzero relation between the logarithmic forms

An injection into the same finite-dimensional target rules out
surjectivity for a map with a nontrivial kernel. No transcendence
degree computation or choice of a basis of a derivation space is needed.
-/

@[expose] public section
noncomputable section
namespace CQL.ExpTangent
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

theorem relation_of_kernel {V : Type*} [AddCommGroup V] [Module K V]
    (e f : V →ₗ[K] (ι → K)) (he : Function.Injective e)
    (u : V) (hu : u ≠ 0) (hf : f u = 0) :
    ∃ c : ι → K, c ≠ 0 ∧ ∀ v, ∑ i, c i * f v i = 0 := by
  classical
  have hproper : LinearMap.range f < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h => ?_
    have hsurj := LinearMap.range_eq_top.mp h
    obtain ⟨g,hg⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
    have hleft (v : V) : g (e v) = v := LinearMap.congr_fun hg v
    have hs : Function.Surjective (f.comp g) := by
      intro y
      obtain ⟨v,rfl⟩ := hsurj y
      exact ⟨e v,by rw [LinearMap.comp_apply,hleft]⟩
    have hi := LinearMap.injective_iff_surjective.mpr hs
    apply hu
    apply he
    apply hi
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hleft,hleft,hf,map_zero]
  obtain ⟨ℓ,hne,hann⟩ := (LinearMap.range f).exists_le_ker_of_lt_top hproper
  let c (i : ι) := ℓ (Pi.single i (1 : K))
  have eq (w : ι → K) : ℓ w = ∑ i, c i * w i := by
    have heq : ∑ i, w i • Pi.single i (1 : K) = w := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    calc
      ℓ w = ℓ (∑ i, w i • Pi.single i (1 : K)) := congrArg ℓ heq.symm
      _ = ∑ i, c i * w i := by simp only [c,map_sum,map_smul,smul_eq_mul,mul_comm]
  refine ⟨c,?_,fun v => (eq _).symm.trans (LinearMap.mem_ker.mp (hann
    (LinearMap.mem_range_self f v)))⟩
  intro hc
  apply hne
  apply LinearMap.ext
  intro w
  rw [eq,hc]
  simp

variable [CharZero K] (D : Derivation ℚ K K) (x z : ι → K)

theorem form_relation [Nonempty ι]
    (hf : FiniteDimensional (IntermediateField.adjoin (constants D) (Set.range z)) K)
    (hi : LinearIndependent ℤ (fun i => D (x i))) (hnz : ∀ i, z i ≠ 0)
    (hd : ∀ i, D (z i) = z i * D (x i)) :
    ∃ c : ι → K, c ≠ 0 ∧ ∀ δ : Derivation (constants D) K K,
      ∑ i, c i * (logD δ (z i) - δ (x i)) = 0 := by
  refine relation_of_kernel (evaluation (constants D) z) (forms (constants D) x z)
    (evaluation_injective z hf) (overConstants D) ?_ ?_
  · intro hn
    obtain ⟨i⟩ := ‹Nonempty ι›
    apply hi.ne_zero i
    exact DFunLike.congr_fun hn (x i)
  · funext i
    change D (z i) / z i - D (x i) = 0
    rw [hd,mul_div_cancel_left₀ _ (hnz i),sub_self]

end CQL.ExpTangent
