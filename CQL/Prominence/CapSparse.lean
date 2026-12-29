module

public import CQL.Prominence.CapAttainment
public import CQL.Prominence.SparseLimits
public import CQL.Prominence.CapExampleSharpness

/-! Sparsity of actual capped rules, including a positive fine-type share,
Appendix G.9.p5–p6. Every replacement preserves actual coarse welfare. -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace CQL.Prominence
variable {J : ℕ}

def capApproaching (M : Market J) (ρ : Fraction) (p : ℕ → Rule J) : Prop :=
  (∀ n, p n ∈ cappedRules ρ) ∧ Tendsto (capProfit M ∘ p) atTop (𝓝 (capValue M ρ))

def capMixedProfit (M : Market J) (share : Fraction) (p : Rule J) : ℝ :=
  (share:ℝ)*capProfit M p+(1-(share:ℝ))*profit M (fineSales M p none)

theorem capped_fixed_mix_replacement (M : Market J) (share : Fraction) (p : Rule J) :
    ∃ r : Rule J, frequency r = frequency p ∧ fractionalCount r ≤ 2 ∧
      capMixedProfit M share p ≤ capMixedProfit M share r ∧ capWelfare M r = capWelfare M p := by
  obtain ⟨r,sparse,keep,better⟩ := two_state_improvement (equilibriumBranch_isBranch M) (share:ℝ) none p
  exact ⟨r,keep.1,sparse,better,congrArg CoarseOutcome.welfare (keep.2.2.2.2 none)⟩

theorem capped_sparse_replacement (M : Market J) (p : Rule J) :
    ∃ r : Rule J, frequency r = frequency p ∧ fractionalCount r ≤ 2 ∧
      capProfit M p ≤ capProfit M r ∧ capWelfare M r = capWelfare M p := by
  obtain ⟨r,hr,number,better,w⟩ := capped_fixed_mix_replacement M 1 p
  exact ⟨r,hr,number,by simpa [capMixedProfit] using better,w⟩

theorem cap_approach_sparse (M : Market J) (ρ : Fraction) (p : ℕ → Rule J) (h : capApproaching M ρ p) :
    ∃ r : ℕ → Rule J, capApproaching M ρ r ∧ ∀ n, fractionalCount (r n) ≤ 2 ∧ capWelfare M (r n) = capWelfare M (p n) := by
  choose r freq counts better w using fun n => capped_sparse_replacement M (p n)
  have cap (n : ℕ) : r n ∈ cappedRules ρ := (freq n).le.trans (h.1 n)
  exact ⟨r,⟨cap,tendsto_of_tendsto_of_tendsto_of_le_of_le h.2 tendsto_const_nhds better (fun n => capProfit_le_value M ρ _ (cap n))⟩,
    fun n => ⟨counts n,w n⟩⟩

theorem exists_capped_sparse_sequence (M : Market J) (ρ : Fraction) :
    ∃ r : ℕ → Rule J, capApproaching M ρ r ∧ ∀ n, fractionalCount (r n) ≤ 2 := by
  have lub := cap_value_lub M ρ
  obtain ⟨x,_,hx,member⟩ := exists_seq_tendsto_sSup (Nonempty.image (capProfit M) ⟨0,zero_mem_cappedRules ρ⟩) ⟨_,lub.1⟩
  choose p hp he using member
  obtain ⟨r,hr,hs⟩ := cap_approach_sparse M ρ p ⟨hp,hx.congr fun n => (he n).symm⟩
  exact ⟨r,hr,fun n => (hs n).1⟩

theorem cap_exact_sparse (M : Market J) (ρ : Fraction) (p : Rule J) (hp : p ∈ cappedRules ρ) (he : capProfit M p = capValue M ρ) :
    ∃ r ∈ cappedRules ρ, capProfit M r = capValue M ρ ∧ fractionalCount r ≤ 2 ∧ capWelfare M r = capWelfare M p := by
  obtain ⟨r,freq,count,better,w⟩ := capped_sparse_replacement M p
  have hr : r ∈ cappedRules ρ := freq.le.trans hp
  exact ⟨r,hr,le_antisymm (capProfit_le_value M ρ r hr) (he.symm.le.trans better),count,w⟩

/-- The two-state requirement is strict even with both types present and an interior cap. -/
theorem mixed_two_states_sharp :
    ∃ (M : Market 3) (share ρ : Fraction), 0 < (share:ℝ) ∧ (share:ℝ) < 1 ∧ 0 < (ρ:ℝ) ∧ (ρ:ℝ) < 1 ∧
      sSup (capMixedProfit M share '' {p ∈ cappedRules ρ | fractionalCount p ≤ 1}) <
      sSup (capMixedProfit M share '' cappedRules ρ) := by
  let share : Fraction := ⟨1/2,by norm_num,by norm_num⟩
  let ρ : Fraction := ⟨1/4,by norm_num,by norm_num⟩
  exact ⟨CapExample.market,share,ρ,by norm_num [share],by norm_num [share],by norm_num [ρ],by norm_num [ρ],
    CapExample.sharp_cap (equilibriumBranch CapExample.market) share ρ (by norm_num [share]) (by norm_num [ρ]) (by norm_num [ρ])⟩

end CQL.Prominence
