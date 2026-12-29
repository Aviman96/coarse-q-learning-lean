module

public import CQL.TransverseEscape.TruncationLoss
import Mathlib.Tactic.Linarith

/-!
# Transfer of local variation to a truncated innovation

December 24, Appendix A, lines 2602–2616.
No Hilbert structure is needed for the transfer. Predictability and
a uniform bound on the operator norm suffice.
-/

@[expose] public section
noncomputable section
namespace CQL.TransverseEscape
open Probability Avoidance ExpandingVariation GenericSelection MeasureTheory Filter Set
open scoped Topology

namespace Variation

variable {Ω E F : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U Z : Ω → E} {A : Ω → E →L[ℝ] F} {K c a : ℝ} {s : Set Ω}

/-- A conditional mean square error of at most `a` costs at most a
factor four in a local lower bound once `K^2 * a ≤ c/4`. -/
theorem image_lower (hm : m ≤ mΩ) (ha : StronglyMeasurable[m] A)
    (hk : ∀ x, ‖A x‖ ≤ K) (hu : MemLp U 2 P) (hz : MemLp Z 2 P)
    (hD : P[fun x => ‖(U - Z) x‖^2 | m] ≤ᵐ[P] fun _ => a)
    (hc : K^2 * a ≤ c/4)
    (hl : ∀ᵐ x ∂P, x ∈ s → c ≤ P[fun y => ‖A y (U y)‖^2 | m] x) :
    ∀ᵐ x ∂P, x ∈ s → c/4 ≤ P[fun y => ‖A y (Z y)‖^2 | m] x := by
  have hd := hu.sub hz
  have he := image_upper hm ha hk hd
  have ht := triangle_sq (image_moment hm ha hk hz) (image_moment hm ha hk hd)
    (image_moment hm ha hk hu) (fun x => by
      rw [Pi.sub_apply,map_sub,add_comm]
      have h := norm_add_le (A x (U x) - A x (Z x)) (A x (Z x))
      rw [sub_add_cancel] at h
      exact h) m
  filter_upwards [hl,he,hD,ht] with x hx hy hb hs hxs
  have h₁ := (hx hxs).trans hs
  have h₂ := hy.trans ((mul_le_mul_of_nonneg_left hb (sq_nonneg K)).trans hc)
  linarith only [h₁,h₂]

end Variation

/-- All estimates at one date. The two lower bounds are kept separate
to distinguish all dates from sufficiently late dates. -/
structure TruncationBounds {Ω E F : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    (P : Measure Ω) (m m' : MeasurableSpace Ω) (U Z : Ω → E) (Y V : Ω → F)
    (b C : ℝ) (g : ℝ → ℝ) : Prop where
  raw : MomentBounds (mΩ := mΩ) P m m' U C
  truncated : MomentBounds (mΩ := mΩ) P m m' Z C
  projected : MomentBounds (mΩ := mΩ) P m m' Y C
  projectedTruncation : MomentBounds (mΩ := mΩ) P m m' V C
  tail : ∀ t : ℝ,
    P[fun x => if t < ‖U x‖ then ‖U x‖^2 else 0 | m] ≤ᵐ[P] fun _ => g t
  lossMoment : MemLp (U - Z) 2 P
  lossSq : P[fun x => ‖U x - Z x‖^2 | m] ≤ᵐ[P] fun _ => g b
  loss : P[fun x => ‖U x - Z x‖ | m] ≤ᵐ[P] fun _ => 2 * g b / b
  norm : ∀ᵐ x ∂P, ‖Z x‖ ≤ 2 * b
  projectedNorm : ∀ᵐ x ∂P, ‖V x‖ ≤ C * b

end CQL.TransverseEscape
