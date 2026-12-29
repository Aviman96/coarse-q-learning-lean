module

public import CQL.Equilibrium.SingletonHitting
public import CQL.Equilibrium.SingletonPriority

/-! December D.9. Explicit mass losses in the residual menu problem.
The product bound applies even when two initial singleton shares tie. -/
@[expose] public section
noncomputable section
namespace CQL.HighSingleton
open Finset
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def hittingGap (h : Assumptions T) : ℝ := leastSingletonMass T * leastCompetitiveMass T h

theorem hittingGap_pos (h : Assumptions T) : 0 < hittingGap T h :=
  mul_pos (leastSingletonMass_pos T h) (leastCompetitiveMass_pos T h)

theorem residual_le_one (R : Finset S) (i : S) : remainingMass T R i ≤ 1 := by
  unfold remainingMass
  exact (sum_le_sum_of_subset_of_nonneg (f := T.parameters.mass) (subset_univ _)
    (fun ω _ _ => (T.parameters.mass_pos ω).le)).trans_eq T.parameters.sum_mass

theorem hittingGap_le_competitive (h : Assumptions T) :
    hittingGap T h ≤ leastCompetitiveMass T h := by
  obtain ⟨i,_⟩ := classes_nonempty T
  have le := (leastSingletonMass_le T i).trans ((singleton_le_remaining T h.singleton
    (mem_univ i)).trans (residual_le_one T _ _))
  exact mul_le_of_le_one_left (leastCompetitiveMass_pos T h).le le

theorem residual_competitive (h : Assumptions T) {R : Finset S} {ω : Menu T.support}
    (hc : 2 ≤ ω.val.card) (sub : ω.val ⊆ R) {i : S} (hi : i ∈ ω.val) :
    mass0 T {i} + leastCompetitiveMass T h ≤ remainingMass T R i := by
  let row : Menu T.support := ⟨{i},h.singleton i⟩
  have ne : row ≠ ω := by
    rintro rfl
    simp [row] at hc
  have incl : ({row,ω} : Finset _) ⊆ remainingRows T R i := by
    apply insert_subset
    · exact (mem_remaining T).mpr ⟨mem_singleton_self _,singleton_subset_iff.mpr (sub hi)⟩
    · exact singleton_subset_iff.mpr ((mem_remaining T).mpr ⟨hi,sub⟩)
  have bound := sum_le_sum_of_subset_of_nonneg (f := T.parameters.mass) incl
    (fun ν _ _ => (T.parameters.mass_pos ν).le)
  rw [sum_pair ne] at bound
  rw [mass0_of_mem T (h.singleton i)]
  exact (add_le_add_right (leastCompetitiveMass_le T h ω hc) _).trans bound

theorem residual_decrement (h : Assumptions T) {R : Finset S} {ω : Menu T.support}
    (hc : 2 ≤ ω.val.card) (sub : ω.val ⊆ R) {p i : S} (hp : p ∈ ω.val) (hi : i ∈ ω.val) :
    leastCompetitiveMass T h + remainingMass T (R.erase p) i ≤ remainingMass T R i := by
  let A := remainingRows T (R.erase p) i
  have miss : ω ∉ A := fun he => notMem_erase p R (((mem_remaining T).mp he).2 hp)
  have incl : insert ω A ⊆ remainingRows T R i := by
    refine insert_subset ((mem_remaining T).mpr ⟨hi,sub⟩) ?_
    intro ν hν
    obtain ⟨hiν,hsub⟩ := (mem_remaining T).mp hν
    exact (mem_remaining T).mpr ⟨hiν,hsub.trans (erase_subset _ _)⟩
  have bound := sum_le_sum_of_subset_of_nonneg (f := T.parameters.mass) incl
    (fun ν _ _ => (T.parameters.mass_pos ν).le)
  rw [sum_insert miss] at bound
  exact (add_le_add_left (leastCompetitiveMass_le T h ω hc) _).trans bound

theorem residual_gap (h : Assumptions T) {R : Finset S} {ω : Menu T.support}
    (hc : 2 ≤ ω.val.card) (sub : ω.val ⊆ R) {p i : S} (hp : p ∈ ω.val) (hi : i ∈ ω.val)
    (ne : i ≠ p) (f : S → ℕ) :
    hittingGap T h ≤ mass0 T {i} / wonMass T (R.erase p) f i - remainingShare T R i := by
  let d := wonMass T (R.erase p) f i
  let u := remainingMass T R i
  let q := mass0 T {i}
  have loss : leastCompetitiveMass T h ≤ u - d := by
    apply le_sub_iff_add_le.mpr
    exact (add_le_add_right (won_le_remaining T _ f i) _).trans (residual_decrement T h hc sub hp hi)
  have hd : 0 < d := ((mass0_pos_iff T _).mpr (h.singleton i)).trans_le
    (singleton_le_won T h.singleton f (mem_erase.mpr ⟨ne,sub hi⟩))
  have hu : 0 < u := remaining_positive T h.singleton (sub hi)
  have du : d * u ≤ 1 := by
    have d1 : d ≤ 1 := (won_le_remaining T _ _ _).trans (residual_le_one T _ _)
    exact (mul_le_of_le_one_right hd.le (residual_le_one T R i)).trans d1
  change hittingGap T h ≤ q/d - q/u
  rw [div_sub_div _ _ hd.ne' hu.ne', mul_comm d q, ← mul_sub, le_div_iff₀ (mul_pos hd hu)]
  exact (mul_le_of_le_one_right (hittingGap_pos T h).le du).trans
    (mul_le_mul (leastSingletonMass_le T i) loss (leastCompetitiveMass_pos T h).le
      ((mass0_pos_iff T _).mpr (h.singleton i)).le)

theorem insider_gap (h : Assumptions T) {i : S} {D : ℝ}
    (lower : mass0 T {i} + leastCompetitiveMass T h ≤ D) (upper : D ≤ 1) :
    hittingGap T h ≤ 1 - mass0 T {i} / D := by
  have hd := (add_pos ((mass0_pos_iff T _).mpr (h.singleton i)) (leastCompetitiveMass_pos T h)).trans_le lower
  rw [le_sub_comm,div_le_iff₀ hd]
  linarith only [lower,hittingGap_le_competitive T h,
    mul_le_of_le_one_right (hittingGap_pos T h).le upper]

end CQL.HighSingleton
