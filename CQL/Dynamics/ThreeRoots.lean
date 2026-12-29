module

public import CQL.Dynamics.RelativePolynomial
public import CQL.Dynamics.ThreeStatistics

/-!
# The relative valuation spectrum at a three-class equilibrium

Identify the two roots in any reference-class chart. Keep the extra
stable roots explicit in the normalized and joint counts.
-/

@[expose] public section
noncomputable section
namespace CQL.ThreeClass

variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)

abbrev normalized := complexCharacteristicRoots (normalizedJacobian T β v)
abbrev joint := complexCharacteristicRoots (jointTangentJacobian T β v)
def relativeSpectrum (a : S) := complexCharacteristicRoots (relative a (assessmentMap T β v))

theorem split (a : S) : normalized T β v = relativeSpectrum T β v a + {-1} :=
  relative_roots a (assessmentMap T β v) (fderiv_assessment_one T β v)

theorem unstable_agree (a : S) :
    unstableRootCount (relativeSpectrum T β v a) = unstableRootCount (normalized T β v) ∧
    unstableRootCount (normalized T β v) = unstableRootCount (joint T β v) := by
  refine ⟨?_, (jointTangentJacobian_hyperbolicity_and_unstable_count T β v).2⟩
  rw [split T β v a]
  simp [unstableRootCount, Multiset.filter_add, Multiset.filter_singleton]

theorem pair_exists (hs : Fintype.card S = 3) (a : S)
    (hh : HyperbolicSpectrum (normalized T β v)) :
    ∃ z w, relativeSpectrum T β v a = {z, w} ∧ Pair (statistic T β v) (d T β v) z w := by
  obtain ⟨z, w, he⟩ := two hs a (assessmentMap T β v)
  refine ⟨z, w, he, ?_⟩
  rw [← trace_formula T β v hs]
  refine full_pair (A := assessmentMap T β v) ?_ hh
  exact (split T β v a).trans (congrArg (· + {-1}) he)

theorem negative_iff (hs : Fintype.card S = 3)
    (hh : HyperbolicSpectrum (normalized T β v)) :
    (∀ y ∈ normalized T β v, y.re < 0) ↔ 0 < d T β v ∧ statistic T β v < 0 := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card S)
  obtain ⟨z, w, hr, hp⟩ := pair_exists T β v hs a hh
  rw [← hp.stable, split T β v a, hr]
  simp

def Expanding (n : ℕ) : Prop :=
  unstableRootCount (normalized T β v) = n ∧ unstableRootCount (joint T β v) = n ∧
  ∀ a, unstableRootCount (relativeSpectrum T β v a) = n

theorem expanding_of_reference (a : S) (n : ℕ)
    (he : unstableRootCount (relativeSpectrum T β v a) = n) : Expanding T β v n := by
  have hh := unstable_agree T β v a
  have hn := hh.1.symm.trans he
  exact ⟨hn, hh.2.symm.trans hn, fun b => (unstable_agree T β v b).1.trans hn⟩

theorem one_unstable (hs : Fintype.card S = 3)
    (hh : HyperbolicSpectrum (normalized T β v)) (hd : d T β v < 0) :
    Expanding T β v 1 := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card S)
  obtain ⟨z, w, hr, hp⟩ := pair_exists T β v hs a hh
  exact expanding_of_reference T β v a 1 (by rw [hr]; exact hp.saddle hd)

theorem positive_unstable (hs : Fintype.card S = 3)
    (hh : HyperbolicSpectrum (normalized T β v)) (hd : 0 < d T β v)
    (ht : 0 ≤ statistic T β v) : 0 < statistic T β v ∧ Expanding T β v 2 ∧
      ∀ a, ∀ y ∈ relativeSpectrum T β v a, 0 < y.re := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card S)
  obtain ⟨z, w, hr, hp⟩ := pair_exists T β v hs a hh
  have he := hp.positive hd ht
  refine ⟨he.1, expanding_of_reference T β v a 2 (by rw [hr]; exact he.2.2.2), ?_⟩
  intro b
  obtain ⟨u, v', hb, pb⟩ := pair_exists T β v hs b hh
  obtain ⟨_, hu, hv, _⟩ := pb.positive hd ht
  simp [hb, hu, hv]

end CQL.ThreeClass
