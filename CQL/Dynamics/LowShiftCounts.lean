module

public import CQL.Dynamics.NegativeCounts

/-!
# Low shifts at every sufficiently high nonexceptional sensitivity

The threshold comes from the same simultaneous menu branches as in
the low-shift stability result. The exceptional set is countable for
every fixed tree in the ordinary library.
-/

@[expose] public section
noncomputable section
namespace CQL.HighSingleton
open CQL.ExpTangent Set

variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S)

def CountsAt (n : ℕ) (β : Sensitivity) : Prop :=
  (sveSet T β).Finite ∧
  n ≤ {v | StableAt T β v}.ncard ∧
  n - 1 ≤ (expandingEquilibria T β).ncard ∧
  2 * n - 1 ≤ (sveSet T β).ncard

theorem counts_of_classification {V : ↥(menuEquilibria T) → Set (Valuation S)}
    {p : ↥(menuEquilibria T) → Sensitivity → Valuation S} {B : Sensitivity} {n : ℕ}
    (hc : BranchClassification T n V p B) {β : Sensitivity} (hb : B ≤ β)
    (hh : ∀ v, IsSVE T β v →
      HyperbolicSpectrum (complexCharacteristicRoots (normalizedJacobian T β v))) :
    CountsAt T n β := by
  let R := range (fun e => p e β)
  have he : ∀ v ∈ R, StableAt T β v := by
    rintro _ ⟨i, rfl⟩
    exact (hc.1.2.2 β hb i).2.1
  have hn : n ≤ R.ncard := (hc.2 β hb).1
  have hf := Regularity.finite_of_regular T (Regularity.regular_of_hyperbolic T β hh)
  have hs : {v | StableAt T β v}.Finite := hf.subset (fun _ hv => hv.1)
  exact ⟨hf, hn.trans (ncard_le_ncard (fun v => he v) hs),
    count_at_hyperbolic T β hh he n hn⟩

theorem low_shift_counts_outside (h : Assumptions T) {z : ℝ} (hz : z < -payoffRange T / hittingGap T h) :
    (exceptional (shift T z)).Countable ∧
    ∃ B : Sensitivity, ∀ β ≥ B, (β : ℝ) ∉ exceptional (shift T z) →
      CountsAt (shift T z) (hittingFamily T).card β := by
  obtain ⟨V, p, B, hc⟩ := low_shift_classification T h hz
  exact ⟨countable_exceptional _, B, fun _ hb hg => counts_of_classification _ hc hb
    (fun _ hv => (hyperbolic_outside _ hg hv).1)⟩

end CQL.HighSingleton
