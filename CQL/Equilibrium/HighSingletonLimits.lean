module

public import CQL.Equilibrium.HighSingletonTies

/-! Genuine mixing at every high-sensitivity joint cluster point, Appendix D.4.
The exclusion of pure profiles uses a common finite-score representation. -/
@[expose] public section
noncomputable section

open Finset Filter Set
open scoped Topology
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

/-- A competitive menu with two distinct classes chosen with positive probability. -/
def Mixes (q : ChoiceProfile H) : Prop :=
  ∃ (ω : Menu H) (i j : S), 2 ≤ ω.val.card ∧ i ≠ j ∧ i ∈ ω.val ∧ j ∈ ω.val ∧
    0 < q.val ω i ∧ 0 < q.val ω j

/-- A feasible finite choice distribution either mixes somewhere or is pure on every row. -/
theorem pure_of_not_mixes (q : ChoiceProfile H) (hn : ¬ Mixes q) :
    ∃ a : Selector H, q = pureProfile a := by
  classical
  have pos (ω : Menu H) : ∃ s ∈ ω.val, 0 < q.val ω s := by
    by_contra! hz
    have zero := sum_eq_zero fun s (hs : s ∈ ω.val) => le_antisymm (hz s hs) (q.nonneg ω s)
    rw [q.sum_row ω] at zero
    norm_num at zero
  choose i hi hp using pos
  let a : Selector H := fun ω => ⟨i ω,hi ω⟩
  have other (ω : Menu H) (s : S) (hne : s ≠ i ω) : q.val ω s = 0 := by
    by_contra hh
    have hs : 0 < q.val ω s := lt_of_le_of_ne (q.nonneg ω s) (Ne.symm hh)
    have hm : s ∈ ω.val := by_contra fun hm => hh (q.of_notMem ω hm)
    exact hn ⟨ω,s,i ω,one_lt_card_iff.mpr ⟨s,i ω,hm,hi ω,hne⟩,hne,hm,hi ω,hs,hp ω⟩
  refine ⟨a,Subtype.ext (funext fun ω => funext fun s => ?_)⟩
  by_cases he : s = i ω
  · rw [he, pureProfile_apply, show (a ω).val = i ω from rfl, ite_eq_left rfl]
    have heq := q.sum_row ω
    rw [sum_eq_single (i ω) (fun j _ hne => other ω j hne) (fun hh => (hh (hi ω)).elim)] at heq
    exact heq
  · simpa [a, pureProfile_apply, he] using other ω s he

private theorem score_strict_of_majority (β : Sensitivity) (v : Valuation S) (ω : Menu H)
    (s : S) (hs : s ∈ ω.val) (half : 1/2 < (logitProfile H β v).val ω s) :
    ∀ r ∈ ω.val, r ≠ s → v r < v s := by
  let q := logitProfile H β v
  intro r hr hrs
  by_contra! hvs
  have order : q.val ω s ≤ q.val ω r := by
    change logit β v ω.val s ≤ logit β v ω.val r
    rw [logit_of_mem β v hs, logit_of_mem β v hr]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hvs β.2))
      (denom_pos β v ⟨s,hs⟩).le
  have hsum : q.val ω r + q.val ω s ≤ 1 := by
    rw [← sum_pair hrs (f := fun t => q.val ω t), ← q.sum_row_univ ω]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => q.nonneg ω t
  change 1/2 < q.val ω s at half
  linarith

theorem strictSelector_of_pure_logit_limit {a : Selector H} {b : ℕ → Sensitivity} {u : ℕ → Valuation S}
    (hq : Tendsto (fun n => logitProfile H (b n) (u n)) atTop (𝓝 (pureProfile a))) :
    ∃ v, IsStrictSelector H v a := by
  have allrows : ∀ᶠ n in atTop, ∀ ω : Menu H, (1:ℝ)/2 < (logitProfile H (b n) (u n)).val ω (a ω) := by
    apply eventually_all.mpr
    intro ω
    have entry := ((continuous_choiceProfile_entry ω (a ω)).tendsto (pureProfile a)).comp hq
    apply entry.eventually_const_lt
    norm_num
  obtain ⟨n,hn⟩ := allrows.exists
  exact ⟨u n,fun ω => score_strict_of_majority (b n) (u n) ω (a ω) (a ω).property (hn ω)⟩

variable (T : ReducedTree S)

/-- Each joint limit along any diverging sequence is a genuine mixed ordinary VE.
This includes the actual high-sensitivity limit whenever the full branch converges. -/
theorem cluster_mixes (h : Assumptions T) {z : ℝ} (hz : cutoff T h < z)
    {b : ℕ → Sensitivity} {u : ℕ → Valuation S} {v : Valuation S} {q : ChoiceProfile T.support}
    (hb : Tendsto b atTop atTop) (hs : ∀ n, IsSVE (shift T z) (b n) (u n))
    (hu : Tendsto u atTop (𝓝 v)) (hq : Tendsto (fun n => logitProfile T.support (b n) (u n)) atTop (𝓝 q)) :
    IsVE (shift T z) v q ∧ Mixes q := by
  have hv := isVE_of_tendsto_logitProfile (shift T z) hb hs hu hq
  refine ⟨hv,?_⟩
  by_contra hn
  obtain ⟨a,rfl⟩ := pure_of_not_mixes q hn
  obtain ⟨w,hw⟩ := strictSelector_of_pure_logit_limit hq
  exact not_implementable_pure T h ((cutoff_nonnegative T h).trans hz.le) ((tieCutoff_le_cutoff T h).trans_lt hz) hw hv

/-- The same competitive menu supports multiple maximizers and multiple positive entries. -/
theorem cluster_tied_maximizers {v : Valuation S} {q : ChoiceProfile T.support} {z : ℝ}
    (hv : IsVE (shift T z) v q) (hm : Mixes q) :
    ∃ (ω : Menu T.support) (i j : S), 2 ≤ ω.val.card ∧ i ≠ j ∧ Maximizes T.support v ω i ∧
      Maximizes T.support v ω j ∧ 0 < q.val ω i ∧ 0 < q.val ω j := by
  obtain ⟨ω,i,j,hc,hne,_,_,hp,hq⟩ := hm
  exact ⟨ω,i,j,hc,hne,hv.1 ω i hp,hv.1 ω j hq,hp,hq⟩

end CQL.HighSingleton
