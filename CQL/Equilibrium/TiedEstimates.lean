module

public import CQL.Equilibrium.TiedBounds
public import CQL.Equilibrium.TiedAssessment

/-! December 24, Lemma B.5, (B.11)–(B.15), physical pp. 68–69.
The selector only has to be strict inside each supported menu (Definition 2).
Every bound uses the same radius, rate and prefactor. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S}
  {u : Valuation S} {a : Selector T.support}

/-- B.5 with a specified strict selector. The winning labels of different
minimizing menus of a losing class may be distinct and tied. -/
theorem IsStrictSelector.tied_estimates (ha : IsStrictSelector T.support u a)
    (he : u ∈ veSet T) : ∃ r η C : ℝ, TiedBounds T u a r η C := by
  obtain ⟨r, η, hr, hη, gaps⟩ := exists_closedBall_strict_gaps T u
  obtain ⟨B, hB, weights⟩ := ha.tied_weight_bounds
  let n : ℝ := Fintype.card S
  let M := ‖payoffMax T - payoffMin T‖
  let C := max B (max (B * M) (max M (n * (n + B) * M)))
  have hWC : B ≤ C := le_max_left _ _
  have hGC : B * M ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hLC : M ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hDC : n * (n + B) * M ≤ C :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hM (s : S) : payoffMax T s - payoffMin T s ≤ M :=
    (le_abs_self _).trans (norm_le_pi_norm (payoffMax T - payoffMin T) s)
  have hC : 0 < C := hB.trans_le hWC
  have center_mem : u ∈ Metric.closedBall u r := Metric.mem_closedBall_self hr.le
  have value (β : Sensitivity) (v : Valuation S) (hv : v ∈ Metric.closedBall u r)
      (s : S) (hs : v = u ∨ s ∈ WinningClasses a) :
      |assessment T β v s - closestAssessment T u s| ≤ C * Real.exp (-((β : ℝ) * η)) := by
    let E := Real.exp (-((β : ℝ) * η))
    have hE : 0 ≤ E := (Real.exp_pos _).le
    refine (assessment_error_le_weight_error_mul_span T β v u s).trans ?_
    calc
      _ ≤ B * E * M := mul_le_mul (weights hη β v (gaps v hv) s hs) (hM s)
        (sub_nonneg.mpr (payoffMin_le_max T s)) (mul_nonneg hB.le hE)
      _ = B * M * E := mul_right_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hGC hE
  have small (β : Sensitivity) (v : Valuation S) (hv : v ∈ Metric.closedBall u r)
      (s : S) (I : Finset S) (hI : ∀ k ∈ I, s ∈ WinningClasses a ∨ k ∉ WinningClasses a) :
      (∑ k ∈ I, |fderiv ℝ (assessment T β) v (Pi.single k 1) s|) ≤
        C * (β : ℝ) * Real.exp (-((β : ℝ) * η)) := by
    have h := ha.tied_subrow_bound (gaps v hv) hB.le β s
      (fun hs => weights hη β v (gaps v hv) s (Or.inr hs)) I hI
    have hn : 0 ≤ n := Nat.cast_nonneg _
    have hsub := (mul_le_mul_of_nonneg_left (hM s)
      (mul_nonneg hn (add_nonneg hn hB.le))).trans hDC
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsub β.coe_nonneg) (Real.exp_pos _).le)
  refine ⟨r, η, C, hr, hη, hC, gaps, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro β _ s
    exact (weights hη β u (gaps u center_mem) s (Or.inl rfl)).trans
      (mul_le_mul_of_nonneg_right hWC (Real.exp_pos _).le)
  · intro β _
    exact (pi_norm_le_iff_of_nonneg (mul_nonneg hC.le (Real.exp_pos _).le)).mpr
      fun s => value β u center_mem s (Or.inl rfl)
  · intro β _ v hv s hs
    exact (ha.closestAssessment_eq_of_winner he hs) ▸ value β v hv s (Or.inr hs)
  · intro β _ v hv s hs
    exact small β v hv s Finset.univ (fun _ _ => Or.inl hs)
  · intro β _ v hv s I hI
    exact small β v hv s I (fun k hk => Or.inr (hI k hk))
  · intro β _ v _ s
    rw [mul_comm C]
    exact (sum_abs_assessment_partial_le T β v s).trans
      (mul_le_mul_of_nonneg_left ((hM s).trans hLC) β.coe_nonneg)

/-- B.5 under the December Definition 2, using an arbitrary supporting VE profile. -/
theorem MenuWiseStrict.tied_estimates (hm : MenuWiseStrict T.support u)
    (he : u ∈ veSet T) :
    ∃ a : Selector T.support, IsStrictSelector T.support u a ∧
      ∃ r η C : ℝ, TiedBounds T u a r η C := by
  obtain ⟨a, ha⟩ := (menuWiseStrict_iff_exists_strictSelector _ _).mp hm
  exact ⟨a, ha, ha.tied_estimates he⟩

end CQL
