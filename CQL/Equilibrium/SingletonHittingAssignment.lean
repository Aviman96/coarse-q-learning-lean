module

public import CQL.Equilibrium.SingletonHittingGap

/-! December D.9. Choose a remaining member of the hitting set of
minimum residual share. No ordering or genericity requirement is imposed
on two labels that never confront one another in a winning menu. -/
@[expose] public section
noncomputable section
namespace CQL.HighSingleton
open Finset
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

structure HitAssignment (h : Assumptions T) (H R : Finset S) (f : S → ℕ) : Prop where
  inj : Set.InjOn f (↑R)
  outside : ∀ i ∈ R, i ∉ H → wonMass T R f i = mass0 T {i}
  inside : ∀ i ∈ R, i ∈ H → mass0 T {i} + leastCompetitiveMass T h ≤ wonMass T R f i
  comparison : ∀ (ω : Menu T.support), 2 ≤ ω.val.card → ω.val ⊆ R →
    ∀ i ∈ ω.val, (∀ j ∈ ω.val, f j ≤ f i) →
      i ∈ H ∧ ∀ j ∈ ω.val, j ∈ H → j ≠ i →
        hittingGap T h ≤ mass0 T {j}/wonMass T R f j - mass0 T {i}/wonMass T R f i

theorem no_residual_competition (h : Assumptions T) {H R : Finset S} (hits : Hits T H)
    (none : ¬ (H ∩ R).Nonempty) : ∃ f, HitAssignment T h H R f := by
  let f := fun i : S => ((Fintype.equivFin S) i).val
  have no (ω : Menu T.support) (hc : 2 ≤ ω.val.card) (sub : ω.val ⊆ R) : False := by
    obtain ⟨i,hi,hh⟩ := hits ω hc
    exact none ⟨i,mem_inter.mpr ⟨hh,sub hi⟩⟩
  refine ⟨f,fun _ _ _ _ he => (Fintype.equivFin S).injective (Fin.ext he),?_,?_,?_⟩
  · intro i hi _
    apply le_antisymm _ (singleton_le_won T h.singleton f hi)
    apply (won_le_remaining T R f i).trans
    rw [← remaining_last T h.singleton i]
    apply sum_le_sum_of_subset_of_nonneg _ (fun ω _ _ => (T.parameters.mass_pos ω).le)
    intro ω hω
    obtain ⟨hiω,sub⟩ := (mem_remaining T).mp hω
    refine (mem_remaining T).mpr ⟨hiω,?_⟩
    intro j hj
    apply mem_singleton.mpr
    by_contra ne
    exact no ω (one_lt_card_iff.mpr ⟨j,i,hj,hiω,ne⟩) sub
  · intro i hi hh
    exact (none ⟨i,mem_inter.mpr ⟨hh,hi⟩⟩).elim
  · exact fun ω hc sub => (no ω hc sub).elim

theorem hitting_assignment (h : Assumptions T) {H : Finset S} (minimal : MinimalHit T H)
    (R : Finset S) (outside : ∀ i, i ∉ H → i ∈ R) :
    ∃ f, HitAssignment T h H R f := by
  induction R using Finset.strongInduction with
  | H R ih =>
    by_cases ne : (H ∩ R).Nonempty
    · obtain ⟨p,hp,minimum⟩ := (H ∩ R).exists_min_image (remainingShare T R) ne
      obtain ⟨ph,pr⟩ := mem_inter.mp hp
      have out (i : S) (hi : i ∉ H) : i ∈ R.erase p :=
        mem_erase.mpr ⟨fun he => hi (he.symm ▸ ph),outside i hi⟩
      obtain ⟨f,hf⟩ := ih (R.erase p) (erase_ssubset pr) out
      let g := topScore R p f
      have low {i : S} (hi : i ∈ R.erase p) : g i = f i := by simp [g,topScore,(mem_erase.mp hi).1]
      have gt {i : S} (hi : i ∈ R.erase p) : g i < g p := below_top (mem_erase.mp hi).2 (mem_erase.mp hi).1
      have mass {i : S} (hi : i ∈ R.erase p) : wonMass T R g i = wonMass T (R.erase p) f i :=
        lower_won T _ (mem_erase.mp hi).2 (mem_erase.mp hi).1
      have pmass : wonMass T R g p = remainingMass T R p := top_won T _ _ _
      refine ⟨g,?_,?_,?_,?_⟩
      · intro i hi j hj eq
        by_cases ip : i = p
        · subst i
          by_contra jne
          exact (gt (mem_erase.mpr ⟨Ne.symm jne,hj⟩)).ne eq.symm
        by_cases jp : j = p
        · subst j
          exact ((gt (mem_erase.mpr ⟨ip,hi⟩)).ne eq).elim
        have ie := mem_erase.mpr ⟨ip,hi⟩
        have je := mem_erase.mpr ⟨jp,hj⟩
        exact hf.inj ie je ((low ie).symm.trans (eq.trans (low je)))
      · intro i _ hi
        exact (mass (out i hi)).trans (hf.outside i (out i hi) hi)
      · intro i hi hh
        by_cases ip : i = p
        · subst i
          obtain ⟨ω,hc,hpω,only⟩ := exclusive_menu T minimal ph
          have sub : ω.val ⊆ R := by
            intro j hj
            by_cases jh : j ∈ H
            · exact (only j hj jh).symm ▸ pr
            · exact outside j jh
          rw [pmass]
          exact residual_competitive T h hc sub hpω
        have ie := mem_erase.mpr ⟨ip,hi⟩
        rw [mass ie]
        exact hf.inside i ie hh
      · intro ω hc sub i hi win
        by_cases ip : i = p
        · subst i
          refine ⟨ph,?_⟩
          intro j hj jh jp
          rw [mass (mem_erase.mpr ⟨jp,sub hj⟩),pmass]
          exact (residual_gap T h hc sub hi hj jp f).trans
            (sub_le_sub_left (minimum j (mem_inter.mpr ⟨jh,sub hj⟩)) _)
        have ie := mem_erase.mpr ⟨ip,sub hi⟩
        have miss : p ∉ ω.val := fun hw => (gt ie).not_ge (win p hw)
        have sub' : ω.val ⊆ R.erase p := by
          intro j hj
          exact mem_erase.mpr ⟨fun he => miss (he ▸ hj),sub hj⟩
        have win' : ∀ j ∈ ω.val, f j ≤ f i := by
          intro j hj
          rw [← low (sub' hj),← low ie]
          exact win j hj
        obtain ⟨mem,gap⟩ := hf.comparison ω hc sub' i hi win'
        refine ⟨mem,?_⟩
        intro j hj jh ne'
        rw [mass (sub' hj),mass ie]
        exact gap j hj jh ne'
    · exact no_residual_competition T h minimal.1 ne

end CQL.HighSingleton
