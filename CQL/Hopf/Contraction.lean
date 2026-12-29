module

public import CQL.Hopf.Angular
public import CQL.Hopf.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing a forced radius to an unforced radius at the same angle

After the forcing falls below κ ε, any initial gap of at most one decays
to a gap of at most ε, with an explicit uniform remainder.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter
open scoped Topology

theorem upper_barrier {f d : ℝ → ℝ} {a κ ε : ℝ} (ha : 0 ≤ a) (he : 0 < ε)
    (hd : ∀ t ≥ 0, HasDerivWithinAt f (d t) (Ici 0) t) (hi : f a ≤ 1)
    (h : ∀ t ≥ a, 0 ≤ f t → d t < κ*(ε-f t)) (t : ℝ) (ht : a ≤ t) :
    f t ≤ ε + exp (-κ*(t-a)) := by
  let B (q : ℝ) := ε + exp (-κ*(q-a))
  have hb (q : ℝ) : HasDerivAt B (κ*(ε-B q)) q := by
    refine ((((hasDerivAt_id' q).sub_const a).const_mul (-κ)).exp.const_add ε).congr_deriv ?_
    unfold B
    ring
  have hc : ContinuousOn f (Icc a t) :=
    fun q hq => ((hd q (ha.trans hq.1)).mono
      (show Icc a t ⊆ Ici 0 from fun _ hu => ha.trans hu.1)).continuousWithinAt
  have h₀ : f a ≤ B a := by simp only [B,sub_self,mul_zero,exp_zero]; linarith
  refine image_le_of_deriv_right_lt_deriv_boundary hc
    (fun q hq => (hd q (ha.trans hq.1)).mono (Ici_subset_Ici.mpr (ha.trans hq.1)))
    h₀ hb ?_ (right_mem_Icc.mpr ht)
  intro q hq heq
  rw [← heq]
  exact h q hq.1 (by rw [heq]; unfold B; positivity)

def decay (s : ℝ) := s^2 / 4

theorem Small.decay_pos {s : ℝ} (h : Small s) : 0 < decay s := by
  have := h.1
  unfold decay
  positivity

theorem Small.ordered {s c x y : ℝ} {n : Pair} (h : Small s)
    (hn : n ∈ unit) (hc : 1/4 ≤ c) (hx : x ∈ band) (hy : y ∈ band) (hle : y ≤ x) :
    c * flow s n x - c * flow s n y ≤ -(decay s)*(x-y) := by
  have hm := h.decreasing hn hy hx hle
  have h₁ := mul_le_mul_of_nonneg_left hm (show 0 ≤ c by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hle))
  unfold decay
  linarith

theorem Small.compare {s a ε : ℝ} {r y c e : ℝ → ℝ} {N : ℝ → Pair} (h : Small s)
    (ha : 0 ≤ a) (he : 0 < ε)
    (hn : ∀ t ≥ 0, N t ∈ unit) (hc : ∀ t ≥ 0, 1/4 ≤ c t)
    (hr : ∀ t ≥ 0, r t ∈ band) (hy : ∀ t ≥ 0, y t ∈ band)
    (hd : ∀ t ≥ 0, HasDerivWithinAt r (c t * flow s (N t) (r t) + e t) (Ici 0) t)
    (hu : ∀ t ≥ 0, HasDerivWithinAt y (c t * flow s (N t) (y t)) (Ici 0) t)
    (herr : ∀ t ≥ a, |e t| < decay s * ε) (t : ℝ) (ht : a ≤ t) :
    |r t - y t| ≤ ε + exp (-(decay s)*(t-a)) := by
  have hwidth : upper - lower ≤ 1 := by norm_num [lower,upper]
  rw [abs_sub_le_iff]
  constructor
  · have hi : r a - y a ≤ 1 := by linarith [(hr a ha).2,(hy a ha).1]
    refine upper_barrier ha he (fun q hq => (hd q hq).sub (hu q hq)) hi ?_ t ht
    intro q hq hle
    have hq' := ha.trans hq
    have hm := h.ordered (hn q hq') (hc q hq') (hr q hq') (hy q hq') (sub_nonneg.mp hle)
    rw [Pi.sub_apply]
    linarith [(abs_lt.mp (herr q hq)).2]
  · have hi : y a - r a ≤ 1 := by linarith [(hy a ha).2,(hr a ha).1]
    refine upper_barrier ha he (fun q hq => (hu q hq).sub (hd q hq)) hi ?_ t ht
    intro q hq hle
    have hq' := ha.trans hq
    have hm := h.ordered (hn q hq') (hc q hq') (hy q hq') (hr q hq') (sub_nonneg.mp hle)
    rw [Pi.sub_apply]
    linarith [(abs_lt.mp (herr q hq)).1]

end CQL.Cycling.Hopf
