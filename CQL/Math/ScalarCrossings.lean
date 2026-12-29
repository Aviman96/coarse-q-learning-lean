module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# One-dimensional convergence from eventual crossing directions

Appendix C.5, lines 1771–1784, PDF p. 69. A bounded continuous-time path
converges if each level of a dense set has only one possible late crossing
direction. Only the derivative at contact with a level matters.
-/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace CQL

/-- A nonzero real-analytic function on the real line has a dense nonzero set. -/
theorem dense_ne_zero_of_analytic {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ) (hn : f ≠ 0) :
    Dense {z | f z ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU hUn
  by_contra he
  obtain ⟨z, hz⟩ := hUn
  apply hn
  apply hf.eq_of_eventuallyEq analyticOnNhd_const (z₀ := z)
  filter_upwards [hU.mem_nhds hz] with y hy
  change f y = 0
  by_contra hnz
  exact he ⟨y,hy,hnz⟩

private theorem no_upcrossing_at_negative_contact {u du : ℝ → ℝ} {c : ℝ}
    (hd : ∀ t ≥ 0, HasDerivWithinAt u (du t) (Ici 0) t)
    (hs : ∀ᶠ t in atTop, u t = c → du t < 0)
    (hl : ∃ᶠ t in atTop, u t < c) (hu : ∃ᶠ t in atTop, c < u t) : False := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp hs
  obtain ⟨a,ha,hua⟩ := frequently_atTop.mp hl (max 0 A)
  obtain ⟨b,hab,hub⟩ := frequently_atTop.mp hu a
  have ha0 : 0 ≤ a := (le_max_left _ _).trans ha
  have hc : ContinuousOn u (Icc a b) := (show ContinuousOn u (Ici 0) from
    HasDerivWithinAt.continuousOn hd).mono
    (fun x hx => ha0.trans hx.1)
  have bound : u b ≤ c := image_le_of_deriv_right_lt_deriv_boundary hc
    (fun t ht => (hd t (ha0.trans ht.1)).mono (Ici_subset_Ici.mpr (ha0.trans ht.1)))
    (B := fun _ => c) hua.le (fun t => hasDerivAt_const t c)
    (fun t ht he => hA t (((le_max_right _ _).trans ha).trans ht.1) he) ⟨hab,le_rfl⟩
  exact hub.not_ge bound

/-- An eventual direction at contact on a dense set precludes recurrent
upcrossings. No strict sign or equilibrium uniqueness is required at the limit. -/
theorem scalar_tendsto_of_contact {u du : ℝ → ℝ} {s : Set ℝ} (hs : Dense s)
    (hd : ∀ t ≥ 0, HasDerivWithinAt u (du t) (Ici 0) t)
    (sign : ∀ c ∈ s, (∀ᶠ t in atTop, u t = c → du t < 0) ∨
      (∀ᶠ t in atTop, u t = c → 0 < du t))
    (upper : atTop.IsBoundedUnder (· ≤ ·) u) (lower : atTop.IsBoundedUnder (· ≥ ·) u) :
    ∃ c : ℝ, Tendsto u atTop (𝓝 c) := by
  apply tendsto_of_no_upcrossings hs _ upper lower
  intro a ha b _ hab
  rintro ⟨hl,hu⟩
  have habove : ∃ᶠ t in atTop, a < u t := hu.mono fun _ h => hab.trans h
  rcases sign a ha with h | h
  · exact no_upcrossing_at_negative_contact hd h hl habove
  · apply no_upcrossing_at_negative_contact (u := fun t => -u t) (du := fun t => -du t)
      (c := -a) (fun t ht => (hd t ht).neg)
    · exact h.mono fun t ht he => neg_neg_of_pos (ht (neg_inj.mp he))
    · exact habove.mono fun _ hx => neg_lt_neg hx
    · exact hl.mono fun _ hx => neg_lt_neg hx

/-- A trajectory and its derivative cannot both have finite limits with a
nonzero limiting derivative. Apply the mean value theorem on each [n,n+1]. -/
theorem zero_of_limited_derivative {u du : ℝ → ℝ} {l d : ℝ}
    (hd : ∀ t ≥ 0, HasDerivWithinAt u (du t) (Ici 0) t)
    (hu : Tendsto u atTop (𝓝 l)) (hdu : Tendsto du atTop (𝓝 d)) : d = 0 := by
  have mvt (n : ℕ) : ∃ t ∈ Ioo (n : ℝ) (n + 1), du t = u (n + 1) - u n := by
    have hcont := (HasDerivWithinAt.continuousOn hd).mono
      (show Icc (n : ℝ) (n + 1) ⊆ Ici 0 from fun _ ht => (Nat.cast_nonneg n).trans ht.1)
    obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope u du (lt_add_one (n : ℝ)) hcont
      (fun t ht => (hd t ((Nat.cast_nonneg n).trans ht.1.le)).hasDerivAt
        (Ici_mem_nhds ((Nat.cast_nonneg n).trans_lt ht.1)))
    exact ⟨t, ht, by simpa using he⟩
  choose t ht he using mvt
  have htend : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun n => (ht n).1.le) tendsto_natCast_atTop_atTop
  have hnext : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => (lt_add_one (n : ℝ)).le) tendsto_natCast_atTop_atTop
  have hdiff := (hu.comp hnext).sub (hu.comp tendsto_natCast_atTop_atTop)
  rw [sub_self] at hdiff
  exact tendsto_nhds_unique (hdu.comp htend) (hdiff.congr fun n => (he n).symm)

end CQL
