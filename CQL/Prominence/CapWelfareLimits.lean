module

public import CQL.Prominence.CapSparse

/-! G.10 optimal direct allocations and the bound on welfare along every capped
profit-approaching sequence. Both value and welfare are evaluated at physical policies. -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace CQL.Prominence
variable {J : ℕ}

def optimalDirectSales (M : Market J) (ρ : Fraction) : Set (Fin J → ℝ) :=
  {d ∈ cappedDirect M ρ | profit M d = capValue M ρ}

def optimalSalesGap (M : Market J) (ρ : Fraction) : ℝ := by
  classical
  exact if (optimalDirectSales M ρ).Nonempty then sSup (salesGap M '' optimalDirectSales M ρ) else 0

theorem compact_optimalDirectSales (M : Market J) (ρ : Fraction) : IsCompact (optimalDirectSales M ρ) :=
  (compact_cappedDirect M ρ).inter_right (isClosed_eq (continuous_cap_objective M) continuous_const)

theorem maximum_optimalSalesGap (M : Market J) (ρ : Fraction) (h : (optimalDirectSales M ρ).Nonempty) :
    IsGreatest (salesGap M '' optimalDirectSales M ρ) (optimalSalesGap M ρ) := by
  classical
  simpa only [optimalSalesGap,ite_eq_left h] using
    ((compact_optimalDirectSales M ρ).image (continuous_salesGap M)).isGreatest_sSup (h.image _)

theorem optimalSalesGap_empty (M : Market J) (ρ : Fraction) (h : optimalDirectSales M ρ = ∅) : optimalSalesGap M ρ = 0 := by
  simp [optimalSalesGap,h]

theorem optimalSalesGap_nonnegative (M : Market J) (ρ : Fraction) : 0 ≤ optimalSalesGap M ρ := by
  rcases (optimalDirectSales M ρ).eq_empty_or_nonempty with h|h
  · rw [optimalSalesGap_empty M ρ h]
  · obtain ⟨d,hd,eq⟩ := (maximum_optimalSalesGap M ρ h).1
    exact (salesGap_nonnegative M hd.1.2.2.2).trans_eq eq

theorem optimalDirect_nonempty_iff (M : Market J) (ρ : Fraction) : (optimalDirectSales M ρ).Nonempty ↔ directValue M ρ = capValue M ρ := by
  constructor
  · rintro ⟨d,hd,he⟩
    refine le_antisymm ((le_max_left _ _).trans_eq (cap_value_eq_max M ρ).symm) ?_
    exact he.symm.le.trans ((direct_maximum M ρ).2 ⟨_,hd,rfl⟩)
  · intro eq
    obtain ⟨d,hd,he⟩ := (direct_maximum M ρ).1
    exact ⟨d,hd,he.trans eq⟩

/-- Approaching policy sales eventually enter each open neighborhood of both programs' optimal allocations. -/
theorem eventually_in_optimal_neighborhood (M : Market J) (ρ : Fraction) (p : ℕ → Rule J) (h : capApproaching M ρ p)
    (U : Set (Fin J → ℝ)) (hU : IsOpen U)
    (cover : ∀ d ∈ cappedDirect M ρ ∪ cappedCompetitor M ρ, profit M d = capValue M ρ → d ∈ U) :
    ∀ᶠ n in atTop, limitSales M (p n) ∈ U := by
  by_contra no
  obtain ⟨f,hf,hnot⟩ := exists_seq_forall_of_frequently (not_eventually.mp no)
  let d (n : ℕ) := limitSales M (p (f n))
  have inSet (n : ℕ) : d n ∈ cappedDirect M ρ ∪ cappedCompetitor M ρ := capped_actual_sales M ρ _ (h.1 _)
  obtain ⟨a,ha,φ,inc,lim⟩ := ((compact_cappedDirect M ρ).union (compact_cappedCompetitor M ρ)).tendsto_subseq inSet
  have prof : profit M a = capValue M ρ := tendsto_nhds_unique (((continuous_cap_objective M).tendsto a).comp lim)
    ((h.2.comp hf).comp inc.tendsto_atTop)
  have inside := cover a ha prof
  have eventuallyInside : ∀ᶠ n in atTop, d (φ n) ∈ U := lim (hU.mem_nhds inside)
  obtain ⟨n,hn⟩ := eventuallyInside.exists
  exact hnot (φ n) hn

/-- At positive value, exact outside-option ties and zero-sales policies drop out uniformly along each sequence. -/
theorem eventually_welfare_identity (M : Market J) (ρ : Fraction) (p : ℕ → Rule J) (h : capApproaching M ρ p) (pos : 0 < capValue M ρ) :
    ∀ᶠ n in atTop, capWelfare M (p n) = M.competitor-salesGap M (limitSales M (p n)) := by
  filter_upwards [h.2.eventually_const_lt (show capValue M ρ/2 < capValue M ρ by linarith)] with n near
  exact welfare_of_strict_surplus M _ (positive_surplus_of_near_profit M ρ _ (h.1 n) near)

theorem eventual_welfare_lower (M : Market J) (ρ : Fraction) (p : ℕ → Rule J) (h : capApproaching M ρ p)
    (pos : 0 < capValue M ρ) {b : ℝ} (hb : b < M.competitor-optimalSalesGap M ρ) :
    ∀ᶠ n in atTop, b < capWelfare M (p n) := by
  let U := {d : Fin J → ℝ | salesGap M d < M.competitor-b}
  have mem := eventually_in_optimal_neighborhood M ρ p h U (isOpen_lt (continuous_salesGap M) continuous_const) (by
    intro d hd he
    change salesGap M d < M.competitor-b
    rcases hd with hd|hd
    · have ha : d ∈ optimalDirectSales M ρ := ⟨hd,he⟩
      have gap := (maximum_optimalSalesGap M ρ ⟨d,ha⟩).2 ⟨_,ha,rfl⟩
      linarith
    · rw [(salesGap_zero_iff M _).mpr hd.2.1]
      linarith [optimalSalesGap_nonnegative M ρ])
  filter_upwards [mem,eventually_welfare_identity M ρ p h pos] with n hn eq
  change salesGap M (limitSales M (p n)) < M.competitor-b at hn
  linarith

theorem cap_welfare_liminf (M : Market J) (ρ : Fraction) (p : ℕ → Rule J) (h : capApproaching M ρ p) (pos : 0 < capValue M ρ) :
    M.competitor-optimalSalesGap M ρ ≤ liminf (capWelfare M ∘ p) atTop := by
  apply le_of_forall_lt_imp_le_of_dense
  intro b hb
  exact le_liminf_of_le (isCoboundedUnder_ge_of_le (x := M.competitor) atTop (fun n => capWelfare_le M (p n)))
    ((eventual_welfare_lower M ρ p h pos hb).mono fun _ ht => ht.le)

end CQL.Prominence
