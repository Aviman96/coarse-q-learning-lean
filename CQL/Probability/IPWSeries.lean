module

public import CQL.Probability.AdaptiveMoments
public import CQL.Probability.MartingaleSums
import Mathlib.Tactic.Linarith

/-!
# Predictable and pre-reward multipliers

A.9. Only conditional second moments of the raw observation are
controlled. The weight may already use the implemented arm.
-/

@[expose] public section
noncomputable section
namespace CQL.Probability.IPW
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

def partialSum (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, f k

def Series (f : ℕ → ℝ) : Prop := ∃ l : ℝ, Tendsto (partialSum f) atTop (𝓝 l)

theorem partial_step (f : ℕ → ℝ) (n : ℕ) : partialSum f (n+1) - partialSum f n = f n := by
  simp [partialSum, Finset.sum_range_succ]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem weighted_series (F : Filtration ℕ mΩ) (G : ℕ → MeasurableSpace Ω)
    (hf : ∀ k, F k ≤ G k) (hg : ∀ k, G k ≤ F (k+1))
    (r m w : ℕ → Ω → ℝ) {M : ℝ}
    (hr : ∀ k, Measurable[F (k+1)] (r k)) (hL : ∀ k, MemLp (r k) 2 P)
    (hm : ∀ k, Measurable[G k] (m k)) (he : ∀ k, P[r k | G k] =ᵐ[P] m k)
    (hM : ∀ k, P[(r k)^2 | G k] ≤ᵐ[P] fun _ => M)
    (hw : ∀ k, Measurable[G k] (w k)) (b : ℕ → ℝ)
    (hb : ∀ k x, |w k x| ≤ b k) (hs : Summable (fun k => b k ^ 2)) :
    ∀ᵐ x ∂P, Series (fun k => w k x * (r k x - m k x)) := by
  let d (k : ℕ) := w k * (r k - m k)
  have hG (k : ℕ) := (hg k).trans (F.le (k+1))
  have htop (k : ℕ) : MemLp (w k) ⊤ P :=
    MemLp.of_bound ((hw k).mono (hG k) le_rfl).aestronglyMeasurable (b k)
      (.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb k x))
  have h (k : ℕ) := boundedWeight_conditionalMoments (hG k) (hL k)
    (hm k) (he k) (hM k) (hw k) (htop k)
  have hd (k : ℕ) : Measurable[F (k+1)] (d k) :=
    ((hw k).mono (hg k) le_rfl).mul ((hr k).sub ((hm k).mono (hg k) le_rfl))
  have hz (k : ℕ) : P[d k | F k] =ᵐ[P] 0 :=
    condExp_zero_of_condExp_zero (hf k) (hG k) (h k).2.1
  have bound (k : ℕ) : (∫ x, d k x ^ 2 ∂P) ≤ b k ^ 2 * |M| := by
    calc
      _ = ∫ x, P[(d k)^2 | G k] x ∂P := (integral_condExp (hG k)).symm
      _ ≤ ∫ _ : Ω, b k ^ 2 * |M| ∂P := by
        apply integral_mono_ae integrable_condExp (integrable_const _)
        filter_upwards [(h k).2.2] with x hx
        refine hx.trans ((mul_le_mul_of_nonneg_left (le_abs_self M) (sq_nonneg _)).trans ?_)
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb k x) 2
      _ = _ := by simp
  refine chronologicalSum_ae_tendsto hd (fun k => (h k).1) hz
    ((∑' k, b k ^ 2) * |M|) fun n => ?_
  refine (Finset.sum_le_sum (fun k _ => bound k)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ (fun k _ => sq_nonneg _)) (abs_nonneg _)

end CQL.Probability.IPW
