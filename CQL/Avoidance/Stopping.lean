module

public import CQL.Avoidance.Testing
import Mathlib.Tactic.Linarith

/-!
# A bounded test on the first block

All tests use the past, including the decision whether to add the next
increment. This limits the overshoot to one bounded increment.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Classical

variable {Ω : Type*}

def stopped (A : ℕ → Set Ω) (Y : ℕ → Ω → ℂ) (N : ℕ) (q : ℝ) : ℕ → Ω → ℂ
  | 0 => 0
  | k+1 => fun ω => stopped A Y N q k ω +
      (if k < N ∧ ω ∈ A k ∧ ‖stopped A Y N q k ω‖ ≤ q then Y k ω else 0)

def keep (A : ℕ → Set Ω) (Y : ℕ → Ω → ℂ) (N : ℕ) (q : ℝ) (k : ℕ) :=
  {ω | k < N ∧ ω ∈ A k ∧ ‖stopped A Y N q k ω‖ ≤ q}

def proxy (A : ℕ → Set Ω) (Y : ℕ → Ω → ℂ) (N : ℕ) (q : ℝ) :=
  gated (keep A Y N q) Y

variable {Y : ℕ → Ω → ℂ} {A : ℕ → Set Ω} {N : ℕ} {q : ℝ}

theorem stopped_step (A : ℕ → Set Ω) (Y : ℕ → Ω → ℂ) (N : ℕ) (q : ℝ) (k : ℕ) :
    stopped A Y N q (k+1) = stopped A Y N q k + proxy A Y N q k := by
  funext ω
  simp only [stopped,Pi.add_apply,proxy,gated,indicator,keep,mem_ofPred_eq]
  split_ifs <;> rfl

theorem stopped_eq (A : ℕ → Set Ω) (Y : ℕ → Ω → ℂ) (N : ℕ) (q : ℝ) (k : ℕ) :
    stopped A Y N q k = accumulate (proxy A Y N q) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [stopped_step,ih,accumulate]

theorem proxy_le (A : ℕ → Set Ω) (Y : ℕ → Ω → ℂ) (N : ℕ) (q : ℝ) (k : ℕ) (ω : Ω) :
    ‖proxy A Y N q k ω‖ ≤ ‖Y k ω‖ := by
  by_cases hw : ω ∈ keep A Y N q k
  · rw [proxy,gated,indicator_of_mem hw]
  · rw [proxy,gated,indicator_of_notMem hw,norm_zero]
    exact norm_nonneg _

theorem stopped_bound (hq : 0 ≤ q) {b : ℝ} (hb : 0 ≤ b)
    (hy : ∀ k ω, ‖Y k ω‖ ≤ b) (k : ℕ) (ω : Ω) :
    ‖accumulate (proxy A Y N q) k ω‖ ≤ q+b := by
  rw [← stopped_eq]
  induction k with
  | zero => simpa [stopped] using add_nonneg hq hb
  | succ k ih =>
    simp only [stopped]
    split
    next h => exact (norm_add_le _ _).trans (add_le_add h.2.2 (hy _ _))
    next => rwa [add_zero]

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℕ mΩ}

theorem keep_at (hA : ∀ k, MeasurableSet[F k] (A k)) (k : ℕ)
    (hk : Measurable[F k] (stopped A Y N q k)) :
    MeasurableSet[F k] (keep A Y N q k) := by
  change MeasurableSet[F k] ({_ω : Ω | k < N} ∩ (A k ∩ {ω | ‖stopped A Y N q k ω‖ ≤ q}))
  let : MeasurableSpace Ω := F k
  exact (MeasurableSet.const _).inter ((hA k).inter (measurableSet_le hk.norm measurable_const))

theorem Innovations.keep_known (h : Innovations P F Y) (hA : ∀ k, MeasurableSet[F k] (A k))
    (N : ℕ) (q : ℝ) (k : ℕ) : MeasurableSet[F k] (keep A Y N q k) := by
  apply keep_at hA
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    rw [stopped_step,proxy,gated]
    exact (ih.mono (F.mono (Nat.le_succ k)) le_rfl).add
      ((h.known k).indicator (F.mono (Nat.le_succ k) _ (keep_at hA k ih)))

theorem Innovations.stopped [IsFiniteMeasure P] (h : Innovations P F Y) (hA : ∀ k, MeasurableSet[F k] (A k))
    (N : ℕ) (q : ℝ) : Innovations P F (proxy A Y N q) :=
  h.gate (h.keep_known hA N q)

end CQL.Avoidance
