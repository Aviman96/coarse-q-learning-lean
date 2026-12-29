module

public import CQL.Equilibrium.SingletonResidualMass

/-! Finite priority assignment on residual menus as in Appendix D.9. -/
@[expose] public section
noncomputable section
namespace CQL.HighSingleton
open Finset
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def topScore (R : Finset S) (p : S) (f : S → ℕ) (i : S) : ℕ :=
  if i = p then R.sup f + 1 else f i

omit [Fintype S] in
theorem below_top {R : Finset S} {p i : S} {f : S → ℕ} (hi : i ∈ R) (hne : i ≠ p) :
    topScore R p f i < topScore R p f p := by
  simpa only [topScore,hne,ite_false,ite_true] using
    Nat.lt_succ_of_le (Finset.le_sup (f := f) hi)

theorem top_won (R : Finset S) (p : S) (f : S → ℕ) :
    wonMass T R (topScore R p f) p = remainingMass T R p := by
  have eq : wonRows T R (topScore R p f) p = remainingRows T R p := by
    ext ω
    rw [mem_won,mem_remaining]
    refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,?_⟩⟩
    intro j hj
    by_cases same : j=p
    · rw [same]
    · exact (below_top (h.2 hj) same).le
  rw [wonMass,remainingMass,eq]

theorem lower_won {R : Finset S} {p i : S} (f : S → ℕ) (hi : i ∈ R) (hne : i ≠ p) :
    wonMass T R (topScore R p f) i = wonMass T (R.erase p) f i := by
  have eq : wonRows T R (topScore R p f) i = wonRows T (R.erase p) f i := by
    ext ω
    simp only [mem_won]
    constructor
    · rintro ⟨hω,hsub,hmax⟩
      have pn : p ∉ ω.val := fun hp => (below_top (f := f) hi hne).not_ge (hmax p hp)
      refine ⟨hω,fun j hj => mem_erase.mpr ⟨fun he => pn (he ▸ hj),hsub hj⟩,?_⟩
      intro j hj
      have jne : j ≠ p := fun he => pn (he ▸ hj)
      simpa only [topScore,hne,jne,ite_false] using hmax j hj
    · rintro ⟨hω, hsub, hmax⟩
      refine ⟨hω,hsub.trans (erase_subset _ _),?_⟩
      intro j hj
      simpa only [topScore,hne,(mem_erase.mp (hsub hj)).1,ite_false] using hmax j hj
  rw [wonMass,wonMass,eq]

/-- At each step the earlier label has a lower eventual singleton share.
Only a pair that both win solely their singleton can use the payoff tie-break. -/
def PriorityOrder (R : Finset S) (reserved : S → Prop) (f : S → ℕ) : Prop :=
  Set.InjOn f (↑R) ∧
  (∀ b ∈ R, reserved b → wonMass T R f b = mass0 T {b} ∧ ∀ i ∈ R, i ≠ b → f b < f i) ∧
  ∀ i ∈ R, ∀ j ∈ R, f i < f j →
    mass0 T {j}/wonMass T R f j < mass0 T {i}/wonMass T R f i ∨
      (wonMass T R f j = mass0 T {j} ∧ wonMass T R f i = mass0 T {i} ∧ anchor T i < anchor T j)

/-- The pivot comparison holds for any compatible final denominator of a
later label, including a designated bottom that wins only its singleton. -/
def PriorityPivot (R : Finset S) (reserved : S → Prop) (p : S) : Prop :=
  p ∈ R ∧ (reserved p → ∀ i ∈ R, i = p) ∧
  ∀ i ∈ R.erase p, ∀ d : ℝ, mass0 T {i} ≤ d → d ≤ remainingMass T (R.erase p) i →
    (reserved i → d = mass0 T {i}) →
    remainingShare T R p < mass0 T {i}/d ∨
      (remainingMass T R p = mass0 T {p} ∧ d = mass0 T {i} ∧ anchor T i < anchor T p)

theorem priority_assignment (single : ∀ i : S, {i} ∈ T.support.menus) (reserved : S → Prop)
    (step : ∀ R : Finset S, R.Nonempty → ∃ p, PriorityPivot T R reserved p)
    (R : Finset S) : ∃ f : S → ℕ, PriorityOrder T R reserved f := by
  induction R using Finset.strongInduction with
  | H R ih =>
    rcases R.eq_empty_or_nonempty with rfl | ne
    · exact ⟨fun _ => 0,by simp [PriorityOrder]⟩
    obtain ⟨p,hp,last,compare⟩ := step R ne
    obtain ⟨f,inj,bottom,order⟩ := ih (R.erase p) (erase_ssubset hp)
    let g := topScore R p f
    have low {i : S} (hi : i ∈ R.erase p) : g i = f i := by simp [g,topScore,(mem_erase.mp hi).1]
    have gt {i : S} (hi : i ∈ R.erase p) : g i < g p := below_top (mem_erase.mp hi).2 (mem_erase.mp hi).1
    have mass {i : S} (hi : i ∈ R.erase p) : wonMass T R g i = wonMass T (R.erase p) f i :=
      lower_won T _ (mem_erase.mp hi).2 (mem_erase.mp hi).1
    have pmass : wonMass T R g p = remainingMass T R p := top_won T _ _ _
    refine ⟨g,?_,?_,?_⟩
    · intro i hi j hj eq
      by_cases ip : i=p
      · subst i
        by_contra jne
        exact (gt (mem_erase.mpr ⟨Ne.symm jne,hj⟩)).ne eq.symm
      by_cases jp : j=p
      · subst j
        exact ((gt (mem_erase.mpr ⟨ip,hi⟩)).ne eq).elim
      have ie := mem_erase.mpr ⟨ip,hi⟩
      have je := mem_erase.mpr ⟨jp,hj⟩
      exact inj ie je ((low ie).symm.trans (eq.trans (low je)))
    · intro b hb reservedB
      by_cases bp : b=p
      · subst b
        have singletonR : R = {p} := Finset.Subset.antisymm (fun i hi => mem_singleton.mpr (last reservedB i hi)) (singleton_subset_iff.mpr hp)
        exact ⟨pmass.trans (singletonR ▸ remaining_last T single p),fun i hi hne => (hne (last reservedB i hi)).elim⟩
      have be := mem_erase.mpr ⟨bp,hb⟩
      obtain ⟨base,smaller⟩ := bottom b be reservedB
      refine ⟨(mass be).trans base,?_⟩
      intro i hi hne
      by_cases ip : i=p
      · exact ip ▸ gt be
      have ie := mem_erase.mpr ⟨ip,hi⟩
      rw [low be,low ie]
      exact smaller i ie hne
    · intro i hi j hj hij
      have ip : i ≠ p := by
        rintro rfl
        rcases eq_or_ne j i with rfl | ne
        · exact hij.false
        · exact hij.not_gt (gt (mem_erase.mpr ⟨ne,hj⟩))
      have ie := mem_erase.mpr ⟨ip,hi⟩
      rw [mass ie]
      by_cases jp : j=p
      · subst j
        rw [pmass]
        exact compare i ie _ (singleton_le_won T single f ie) (won_le_remaining T _ _ i)
          (fun hr => (bottom i ie hr).1)
      have je := mem_erase.mpr ⟨jp,hj⟩
      rw [mass je]
      exact order i ie j je (by rwa [←low ie,←low je])

end CQL.HighSingleton
