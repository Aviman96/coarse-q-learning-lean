module

public import CQL.Avoidance.Telescope
public import CQL.Avoidance.Divergence
public import CQL.Avoidance.RelativeNoise
import Mathlib.Tactic.Abel

/-!
# Restart at an arbitrary calendar date

The weighted observations are computed from the actual cumulative
innovation differences. They preserve the physical chronology.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter Isolation MeasureTheory ProbabilityTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℕ mΩ} {X Y : ℕ → Ω → ℂ}
    {A : ℕ → Set Ω} {C B b : ℝ}

def later (F : Filtration ℕ mΩ) (n : ℕ) : Filtration ℕ mΩ :=
  ⟨fun k => F (n+k),fun _ _ h => F.mono (Nat.add_le_add_left h n),fun k => F.le (n+k)⟩

theorem Innovations.later (h : Innovations P F X) (n : ℕ) :
    Innovations P (CQL.Avoidance.later F n) (fun k => X (n+k)) :=
  ⟨fun k => h.known (n+k),fun k => h.moment (n+k),fun k => h.centered (n+k)⟩

theorem Test.later (h : Test P F X Y A C B b) (n : ℕ) :
    Test P (CQL.Avoidance.later F n) (fun k => X (n+k)) (fun k => Y (n+k))
      (fun k => A (n+k)) C B b :=
  ⟨h.main.later n,h.proxy.later n,fun k => h.known (n+k),fun k => h.moment (n+k),
    fun k => h.bounded (n+k),fun k => h.excite (n+k)⟩

variable {I E : Type*} [Fintype I] {κ : Prior I}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : ℕ → Ω → E} {u : Ω → ℕ → E} {f : E → E} {p : E} {r : ℝ}

def shiftedNoise (u : Ω → ℕ → E) (n : ℕ) (ω : Ω) (k : ℕ) := u ω (n+k) - u ω n

omit mΩ in
theorem restart (he : ∀ ω j, W (j+1) ω - W j ω =
      commonGain κ j • f (W j ω) + (u ω (j+1) - u ω j))
    {ω : Ω} {ρ : ℝ} {n : ℕ} (hw : ∀ k ≥ n, dist (W k ω) p < r)
    (hu : ∀ k ≥ n, ‖u ω k - u ω n‖ ≤ ρ) (T : ℕ) :
    Path f p r (mesh κ n) T ρ (fun k => W (n+k) ω) (shiftedNoise u n ω) := by
  refine ⟨fun k _ => hw _ (Nat.le_add_right n k),fun k _ => hu _ (Nat.le_add_right n k),?_⟩
  intro k _
  simp only [shiftedNoise,mesh,← Nat.add_assoc]
  rw [sub_eq_iff_eq_add.mp (he ω (n+k))]
  abel

omit mΩ in
theorem restarted_sum {L : Obs E} (z : ℂ)
    (hu : ∀ ω k, L (u ω (k+1) - u ω k) = (commonGain κ k : ℂ) * X k ω)
    (n T : ℕ) (ω : Ω) :
    accumulate (weight (coefficient κ z n) (fun k => X (n+k))) T ω =
      observedSum (mesh κ n) z L (shiftedNoise u n ω) T := by
  rw [accumulate_sum,observedSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [weight_apply,coefficient,observed,shiftedNoise,shiftedNoise,← Nat.add_assoc,
    sub_sub_sub_cancel_right,hu,mul_assoc]
  rfl

end CQL.Avoidance
