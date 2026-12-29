module

public import CQL.Ends.Graph

/-!
# Local index and complete high slices of each component

Use the component formula (B.4) with the actual Brouwer index.
The cardinality bound and the regular sign rule exclude two points
on the principal component and one on any other component.
-/

@[expose] public section
noncomputable section
namespace CQL.Ends
open Set Direct Degree Folds Regularity ExpTangent
open scoped Classical
variable {S : Type*} [Fintype S] [DecidableEq S]
    {T : ReducedTree S} {β B : Sensitivity} {U : Set (ℝ × Valuation S)}
    {v w : Valuation S}

theorem Component.finite (hu : Component T U) (β : Sensitivity) :
    (slices U β).Finite :=
  (finite_all_fibers T β).subset fun _ hv => hu.equilibrium hv

theorem Component.sum (hu : Component T U) (β : Sensitivity) :
    ∑ v ∈ (hu.finite β).toFinset, equilibriumIndex T β v =
      if U = principal T then 1 else 0 := by
  have hs := component_degree T hu β
  rw [indexSum,← Finset.sum_filter] at hs
  have he : (hu.finite β).toFinset =
      (finite_all_fibers T β).toFinset.filter (· ∈ slices U β) := by
    ext x
    simp only [Set.Finite.mem_toFinset,Finset.mem_filter]
    exact ⟨fun h => ⟨hu.equilibrium h,h⟩,fun h => h.2⟩
  rwa [he]

theorem Component.one_sum (hu : Component T U) (he : slices U β = {v}) :
    equilibriumIndex T β v = if U = principal T then 1 else 0 := by
  have hv : (hu.finite β).toFinset = {v} := by ext; simp [he]
  simpa only [hv,Finset.sum_singleton] using hu.sum β

theorem Component.two_sum (hu : Component T U) (hne : v ≠ w) (he : slices U β = {v,w}) :
    equilibriumIndex T β v + equilibriumIndex T β w =
      if U = principal T then 1 else 0 := by
  have hv : (hu.finite β).toFinset = {v,w} := by ext; simp [he]
  simpa only [hv,Finset.sum_pair hne] using hu.sum β

variable (hm : MorseGraph T)
    (hb : IsGreatest (insert (0:ℝ) (exceptional T)) (B : ℝ)) (hβ : B < β)

include hb hβ in
theorem Component.sign (hu : Component T U) (hv : v ∈ slices U β) :
    equilibriumIndex T β v = 1 ∨ equilibriumIndex T β v = -1 := by
  have he := hu.equilibrium hv
  rw [regular_rule T β he (last_regular hb hβ _ he)]
  split <;> simp

include hm hb hβ

theorem principal_slice :
    ∃ v, slices (principal T) β = {v} ∧ equilibriumIndex T β v = 1 := by
  have hu := principal_is_component T
  obtain ⟨v,_,hv,_⟩ := principal_nonzero T β
  have he : slices (principal T) β = {v} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨hv,?_⟩
    intro w hw
    by_contra hne
    have hs := hu.two_sum hne (hu.pair hm hb hβ hw hv hne)
    rw [ite_eq_left rfl] at hs
    have hv' := hu.sign hb hβ hv
    have hw' := hu.sign hb hβ hw
    omega
  exact ⟨v,he,(hu.one_sum he).trans (ite_eq_left rfl)⟩

theorem Component.other_slice (hu : Component T U) (ho : U ≠ principal T)
    (hn : (slices U β).Nonempty) :
    ∃ v w, v ≠ w ∧ slices U β = {v,w} ∧ equilibriumIndex T β v = 1 ∧
      equilibriumIndex T β w = -1 := by
  obtain ⟨v,hv⟩ := hn
  have hv' := hu.sign hb hβ hv
  have hex : ∃ w ∈ slices U β, v ≠ w := by
    by_contra! h
    have hs := hu.one_sum (eq_singleton_iff_unique_mem.mpr ⟨hv,fun w hw => (h w hw).symm⟩)
    rw [ite_eq_right ho] at hs
    omega
  obtain ⟨w,hw,hne⟩ := hex
  have he := hu.pair hm hb hβ hv hw hne
  have hs := hu.two_sum hne he
  rw [ite_eq_right ho] at hs
  rcases hv' with hv' | hv'
  · exact ⟨v,w,hne,he,hv',by omega⟩
  exact ⟨w,v,hne.symm,hu.pair hm hb hβ hw hv hne.symm,by omega,hv'⟩

/-- This inequality applies to all positive-index candidates in the
D.11 count without assuming stability in its converse direction. -/
theorem Component.unique_positive (hu : Component T U)
    (hv : v ∈ slices U β) (hw : w ∈ slices U β)
    (hi : equilibriumIndex T β v = 1) (hj : equilibriumIndex T β w = 1) : v = w := by
  by_contra hne
  have hs := hu.two_sum hne (hu.pair hm hb hβ hv hw hne)
  split at hs <;> omega

theorem Component.unique_negative (hu : Component T U)
    (hv : v ∈ slices U β) (hw : w ∈ slices U β)
    (hi : equilibriumIndex T β v = -1) (hj : equilibriumIndex T β w = -1) : v = w := by
  by_contra hne
  have hs := hu.two_sum hne (hu.pair hm hb hβ hv hw hne)
  split at hs <;> omega

end CQL.Ends
