module

public import CQL.TransverseEscape.MomentData

/-!
# Survival histories and the first exit date

December 24, Appendix A, lines 2606–2617.
`alive H n k` records survival through date `k` inclusive. This is
known before the step at `k`. On this event the stopped coordinate
at `k+1` uses that actual date even if the new state is outside.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set MeasureTheory
variable {Ω U : Type*} {n k : ℕ} {x : Ω} {H : ℕ → Set Ω}

def alive (H : ℕ → Set Ω) (n k : ℕ) : Set Ω :=
  {x | ∀ i, n ≤ i → i ≤ k → x ∈ H i}

def remains (H : ℕ → Set Ω) (n : ℕ) : Set Ω :=
  {x | ∀ i ≥ n, x ∈ H i}

theorem alive_now (h : x ∈ alive H n k) (hk : n ≤ k) : x ∈ H k := h k hk le_rfl

theorem alive_anti (H : ℕ → Set Ω) (n : ℕ) : Antitone (alive H n) :=
  fun _ _ h _ hx i hi hk => hx i hi (hk.trans h)

theorem remains_alive (H : ℕ → Set Ω) (n k : ℕ) : remains H n ⊆ alive H n k :=
  fun _ hx i hi _ => hx i hi

theorem alive_known {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    (hH : ∀ i, MeasurableSet[ℱ i] (H i)) (n k : ℕ) : MeasurableSet[ℱ k] (alive H n k) := by
  have he : alive H n k = ⋂ i : ↥(Finset.Icc n k), H i.val := by
    ext x
    simp [alive, Finset.mem_Icc, and_imp]
  rw [he]
  exact MeasurableSet.iInter fun i =>
    (ℱ.mono (Finset.mem_Icc.mp i.property).2) _ (hH _)

theorem remains_known {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    (hH : ∀ i, MeasurableSet[ℱ i] (H i)) (n : ℕ) : MeasurableSet (remains H n) := by
  have he : remains H n = ⋂ i : {i : ℕ // n ≤ i}, H i.val := by
    ext x
    simp [remains]
  rw [he]
  exact MeasurableSet.iInter fun i => (ℱ.le _) _ (hH _)

open scoped Classical in
/-- The state date at k, capped by the first failure on or after n. -/
def stoppedDate (H : ℕ → Set Ω) (n k : ℕ) (x : Ω) : ℕ :=
  if h : ∃ i, n ≤ i ∧ x ∉ H i then min k (Nat.find h) else k

theorem stopped_date_start (H : ℕ → Set Ω) (n : ℕ) (x : Ω) : stoppedDate H n n x = n := by
  classical
  unfold stoppedDate
  split
  next h => exact min_eq_left (Nat.find_spec h).1
  next => rfl

theorem stopped_date_step (_hk : n ≤ k) (hx : x ∈ alive H n k) :
    stoppedDate H n k x = k ∧ stoppedDate H n (k+1) x = k+1 := by
  classical
  by_cases h : ∃ i, n ≤ i ∧ x ∉ H i
  · have hl : k < Nat.find h := lt_of_not_ge fun ha =>
      (Nat.find_spec h).2 (hx _ (Nat.find_spec h).1 ha)
    exact ⟨by rw [stoppedDate, dite_eq_left h, min_eq_left hl.le],
      by rw [stoppedDate, dite_eq_left h, min_eq_left hl]⟩
  · simp [stoppedDate, h]

theorem stopped_date_after (hx : x ∉ alive H n k) :
    stoppedDate H n (k+1) x = stoppedDate H n k x := by
  classical
  simp only [alive, mem_ofPred_eq, not_forall] at hx
  obtain ⟨i, hi, hle, hx⟩ := hx
  have h : ∃ j, n ≤ j ∧ x ∉ H j := ⟨i, hi, hx⟩
  have hb : Nat.find h ≤ k := (Nat.find_min' h ⟨hi, hx⟩).trans hle
  rw [stoppedDate, stoppedDate, dite_eq_left h, dite_eq_left h, min_eq_right (hb.trans (Nat.le_succ k)),
    min_eq_right hb]

end CQL.TransverseEscape
