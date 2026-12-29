module

public import CQL.Projection.SpanReduction
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# An elementary bound from finite-sample interpolation

Isolate a single sample point by successive affine factors. The
dimension argument applies to every finite sample with no assumption
that the full polynomial zero set has already been proved finite.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open CQL.Orientation Set Submodule Function

variable {ι J : Type*} [Fintype ι] {d : ℕ} {x : J → Space ι}

theorem separate (hx : Injective x) (j : J) (s : Finset J) (hj : j ∉ s) :
    ∃ (d : ℕ) (f : Space ι → ℝ), Degree d f ∧ f (x j) = 1 ∧ ∀ k ∈ s, f (x k) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,fun _ => 1,Degree.const _,rfl,by simp⟩
  | @insert k s _ ih =>
    have hn : j ≠ k := fun he => hj (he.symm ▸ Finset.mem_insert_self _ _)
    have hs : j ∉ s := fun h => hj (Finset.mem_insert_of_mem h)
    obtain ⟨n,f,hf,he,hz⟩ := ih hs
    obtain ⟨i,hi⟩ : ∃ i, x j i ≠ x k i := by
      by_contra! h
      exact hn (hx (funext h))
    let g (y : Space ι) := (x j i - x k i)⁻¹ * (y i - x k i)
    have hg : Degree 1 g := Degree.scale _ ((Degree.coord i).sub (Degree.const _))
    refine ⟨n+1,_,hf.mul hg,?_,?_⟩
    · simp [he, g, sub_ne_zero.mpr hi]
    · intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · simp [g]
      · simp [hz _ hl]

variable [Fintype J]

theorem full_span (hx : Injective x)
    (h : ∀ i : ι, ∃ f : Space ι → ℝ, Degree d f ∧ ∀ j, (x j i)^(d+1) = f (x j)) :
    box x d = ⊤ := by
  classical
  apply eq_top_iff.mpr
  intro u _
  choose n f hf he hz using fun j => separate hx j (Finset.univ.erase j) (Finset.notMem_erase _ _)
  have hu : u = ∑ j : J, u j • (fun k => f j (x k)) := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp [he]
    · intro j _ hj
      simp [hz j k (Finset.mem_erase.mpr ⟨Ne.symm hj,Finset.mem_univ _⟩)]
    · simp
  rw [hu]
  exact (box x d).sum_mem fun j _ => (box x d).smul_mem _ (restrict_degree x h (hf j))

theorem sample_bound (hx : Injective x)
    (h : ∀ i : ι, ∃ f : Space ι → ℝ, Degree d f ∧ ∀ j, (x j i)^(d+1) = f (x j)) :
    Fintype.card J ≤ (d+1) ^ Fintype.card ι := by
  classical
  have hb : Module.finrank ℝ (box x d) ≤ Fintype.card (ι → Fin (d+1)) :=
    finrank_range_le_card _
  rw [full_span hx h, finrank_top, Module.finrank_pi_fintype, Fintype.card_fun,
    Fintype.card_fin] at hb
  simpa using hb

end CQL.Projection
