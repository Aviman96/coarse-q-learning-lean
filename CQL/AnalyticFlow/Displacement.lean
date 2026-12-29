module

public import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.Order.IntermediateValue

/-!
# Displacement of an analytic map of a real interval

The alternatives on the two punctured sides may differ. No fixed sign
on their union is asserted. See December E.6, lines 5835–5842.
-/

@[expose] public section
noncomputable section

namespace CQL.AnalyticFlow

open Set Filter
open scoped Topology

/-- Either the map is locally the identity, or its displacement has
a strict constant sign on each sufficiently short punctured side. -/
def DisplacementAlternative (P : ℝ → ℝ) (a : ℝ) : Prop :=
  (∀ᶠ r in 𝓝 a, P r = r) ∨
    ((∀ᶠ r in 𝓝[<] a, P r < r) ∨ (∀ᶠ r in 𝓝[<] a, r < P r)) ∧
    ((∀ᶠ r in 𝓝[>] a, P r < r) ∨ (∀ᶠ r in 𝓝[>] a, r < P r))

private theorem strict_sign {P : ℝ → ℝ} {S : Set ℝ} (hc : IsPreconnected S)
    (h : ∀ r ∈ S, ContinuousAt P r ∧ P r ≠ r) :
    (∀ r ∈ S, P r < r) ∨ ∀ r ∈ S, r < P r := by
  by_cases hn : ∀ r ∈ S, P r < r
  · exact Or.inl hn
  push Not at hn
  obtain ⟨r, hr, hpr⟩ := hn
  right
  intro s hs
  by_contra! hps
  have ha : ContinuousOn P S := fun u hu => (h u hu).1.continuousWithinAt
  have hb : ContinuousOn (fun u => P u - u) S := ha.sub continuousOn_id
  obtain ⟨u, hu, he⟩ := hc.intermediate_value hs hr hb
    (show (0 : ℝ) ∈ Icc (P s - s) (P r - r) from
      ⟨sub_nonpos.mpr hps, sub_nonneg.mpr hpr⟩)
  exact (h u hu).2 (sub_eq_zero.mp he)

theorem displacement_alternative {P : ℝ → ℝ} {a : ℝ} (ha : AnalyticAt ℝ P a) :
    DisplacementAlternative P a := by
  rcases ha.eventually_eq_or_eventually_ne analyticAt_id with h | h
  · exact Or.inl h
  right
  have hn : ∀ᶠ r in 𝓝 a, r ≠ a → P r ≠ r := eventually_nhdsWithin_iff.mp h
  obtain ⟨l, u, h₀, hv⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (ha.eventually_continuousAt.and hn)
  constructor
  · have hs : ∀ r ∈ Ioo l a, ContinuousAt P r ∧ P r ≠ r := by
      intro r hr
      have hh := hv (show r ∈ Ioo l u from ⟨hr.1, hr.2.trans h₀.2⟩)
      exact ⟨hh.1, hh.2 hr.2.ne⟩
    exact (strict_sign isPreconnected_Ioo hs).imp
      (fun hh => mem_of_superset (Ioo_mem_nhdsLT h₀.1) (fun _ h => hh _ h))
      (fun hh => mem_of_superset (Ioo_mem_nhdsLT h₀.1) (fun _ h => hh _ h))
  · have hs : ∀ r ∈ Ioo a u, ContinuousAt P r ∧ P r ≠ r := by
      intro r hr
      have hh := hv (show r ∈ Ioo l u from ⟨h₀.1.trans hr.1, hr.2⟩)
      exact ⟨hh.1, hh.2 hr.1.ne'⟩
    exact (strict_sign isPreconnected_Ioo hs).imp
      (fun hh => mem_of_superset (Ioo_mem_nhdsGT h₀.2) (fun _ h => hh _ h))
      (fun hh => mem_of_superset (Ioo_mem_nhdsGT h₀.2) (fun _ h => hh _ h))

end CQL.AnalyticFlow
