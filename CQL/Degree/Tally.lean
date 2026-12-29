module

public import CQL.Math.RegularIndex
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Integer sums of regular signs on arbitrary subsets

Bounded displacement and regularity imply finiteness of the zero set.
The whole-space oriented count is the previously verified integer one.
-/

@[expose] public section
noncomputable section
namespace CQL.Degree
open CQL.Orientation Set Function Filter
open scoped ContDiff Topology Classical
variable {ι : Type*} [Fintype ι]

structure Good (F : Space ι → Space ι) : Prop where
  smooth : ContDiff ℝ ∞ F
  bound : ∃ B, ∀ x, ‖x - F x‖ ≤ B
  regular : ∀ x ∈ zeros F, jac F x ≠ 0

def orientation (F : Space ι → Space ι) (x : Space ι) : ℤ :=
  if 0 < jac F x then 1 else -1

def marker (F : Space ι → Space ι) (U : Set (Space ι)) (x : Space ι) : ℤ :=
  if x ∈ zeros F ∧ x ∈ U then orientation F x else 0

def tally (F : Space ι → Space ι) (U : Set (Space ι)) : ℤ := ∑ᶠ x, marker F U x

variable {F G : Space ι → Space ι} {U V : Set (Space ι)}

theorem Good.finite (h : Good F) : (zeros F).Finite :=
  zeros_finite h.smooth h.bound.choose_spec h.regular

theorem Good.support (h : Good F) (U : Set (Space ι)) : HasFiniteSupport (marker F U) := by
  refine h.finite.subset fun x hx => ?_
  by_contra hn
  exact hx (by simp [marker,hn])

theorem Good.total (h : Good F) : tally F univ = 1 := by
  let _ : Fintype ↥(zeros F) := h.finite.fintype
  let s := h.finite.toFinset
  have hs : ∀ x, x ∈ s ↔ x ∈ zeros F := fun _ => h.finite.mem_toFinset
  have ht : tally F univ = ∑ x ∈ s, marker F univ x := by
    refine finsum_eq_sum_of_support_subset _ fun x hx => (hs x).mpr ?_
    by_contra hn
    exact hx (by simp [marker,hn])
  rw [ht,Finset.sum_subtype (p := fun x => x ∈ zeros F) s hs]
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sum,Int.cast_one,← sum_sign h.smooth h.bound.choose_spec h.regular]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [marker,x.property,orientation,Orientation.sign]

theorem Good.partition (h : Good F) (U : Set (Space ι)) : tally F U + tally F Uᶜ = 1 := by
  rw [← h.total,tally,tally,tally,← finsum_add_distrib (h.support U) (h.support Uᶜ)]
  congr 1
  funext x
  by_cases hx : x ∈ U <;> simp [marker,hx]

omit [Fintype ι] in
theorem tally_eq (he : ∀ x ∈ U, x ∈ zeros F ∨ x ∈ zeros G → F =ᶠ[𝓝 x] G) :
    tally F U = tally G U := by
  unfold tally
  congr 1
  funext x
  by_cases hx : x ∈ U
  · by_cases hr : x ∈ zeros F ∨ x ∈ zeros G
    · have h := he x hx hr
      have hh : x ∈ zeros F ↔ x ∈ zeros G := by
        change F x = 0 ↔ G x = 0
        rw [h.eq_of_nhds]
      simp only [marker,hh,orientation,jac,h.fderiv_eq (𝕜 := ℝ)]
      rfl
    · push Not at hr
      simp [marker,hr]
  simp [marker,hx]

omit [Fintype ι] in
theorem tally_zero (he : ∀ x ∈ U, F x ≠ 0) : tally F U = 0 := by
  have hz : marker F U = fun _ => 0 := by
    funext x
    by_cases hx : x ∈ U
    · simp [marker,zeros,he x hx]
    · simp [marker,hx]
  simp [tally,hz]

end CQL.Degree
