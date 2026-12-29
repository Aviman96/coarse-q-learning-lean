module

public import CQL.Equilibrium.HighSingletonComparison
public import CQL.Equilibrium.HighSingletonLimits

/-! Distinct joint high-shift SVE clusters have distinct positive choice
patterns. This finite-pattern argument supplies a direct route to full selection. -/
@[expose] public section
noncomputable section

open Finset Filter
open scoped Topology
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

/-- A finite real score vector orders every strict relative probability
comparison between two limiting logit profiles on the same row. -/
theorem exists_difference_score {q r : ChoiceProfile H}
    {b c : ℕ → Sensitivity} {u w : ℕ → Valuation S}
    (hq : Tendsto (fun n => logitProfile H (b n) (u n)) atTop (𝓝 q))
    (hr : Tendsto (fun n => logitProfile H (c n) (w n)) atTop (𝓝 r)) :
    ∃ d : Valuation S, ∀ (ω : Menu H) (i j : S), i ∈ ω.val → j ∈ ω.val →
      q.val ω i * r.val ω j < q.val ω j * r.val ω i → d i < d j := by
  let d := fun (n : ℕ) (s : S) => (b n : ℝ)*u n s - (c n : ℝ)*w n s
  have cmp (ω : Menu H) (i j : S) :
      ∀ᶠ n in atTop, i ∈ ω.val → j ∈ ω.val → q.val ω i*r.val ω j < q.val ω j*r.val ω i → d n i < d n j := by
    by_cases h : i ∈ ω.val ∧ j ∈ ω.val ∧ q.val ω i*r.val ω j < q.val ω j*r.val ω i
    · have lq (s : S) : Tendsto (fun n => logit (b n) (u n) ω.val s) atTop (𝓝 (q.val ω s)) :=
        ((continuous_choiceProfile_entry ω s).tendsto q).comp hq
      have lr (s : S) : Tendsto (fun n => logit (c n) (w n) ω.val s) atTop (𝓝 (r.val ω s)) :=
        ((continuous_choiceProfile_entry ω s).tendsto r).comp hr
      have event := ((lq i).mul (lr j)).eventually_lt ((lq j).mul (lr i)) h.2.2
      filter_upwards [event] with n hn _ _ _
      change logit (b n) (u n) ω.val i * logit (c n) (w n) ω.val j <
        logit (b n) (u n) ω.val j * logit (c n) (w n) ω.val i at hn
      rw [logit_of_mem _ _ h.1,logit_of_mem _ _ h.2.1,logit_of_mem _ _ h.2.1,logit_of_mem _ _ h.1,
        div_mul_div_comm,div_mul_div_comm,← Real.exp_add,← Real.exp_add] at hn
      have expLt := (div_lt_div_iff_of_pos_right (mul_pos (denom_pos (b n) (u n) ⟨i,h.1⟩)
        (denom_pos (c n) (w n) ⟨i,h.1⟩))).mp hn
      dsimp [d]
      linarith only [Real.exp_lt_exp.mp expLt]
    · exact .of_forall fun _ hi hj hh => (h ⟨hi,hj,hh⟩).elim
  have event : ∀ᶠ n in atTop, ∀ (ω : Menu H) (i j : S), i ∈ ω.val → j ∈ ω.val →
      q.val ω i*r.val ω j < q.val ω j*r.val ω i → d n i < d n j :=
    eventually_all.mpr fun ω => eventually_all.mpr fun i => eventually_all.mpr (cmp ω i)
  obtain ⟨n,hn⟩ := event.exists
  exact ⟨d n,hn⟩

private theorem some_increase (q r : ChoiceProfile H) (ω : Menu H) {i : S}
    (hi : q.val ω i < r.val ω i) : ∃ j, r.val ω j < q.val ω j := by
  by_contra! h
  have hs := sum_lt_sum (fun j (_ : j ∈ (univ : Finset S)) => h j) ⟨i,mem_univ _,hi⟩
  rw [q.sum_row_univ,r.sum_row_univ] at hs
  exact hs.false

private theorem equal_of_positive {q : ChoiceProfile H} {v : Valuation S}
    (g : Greedy H v q) {ω : Menu H} {i j : S} (hi : 0 < q.val ω i) (hj : 0 < q.val ω j) :
    v i = v j :=
  le_antisymm ((g ω j hj).2 i (g ω i hi).1) ((g ω i hi).2 j (g ω j hj).1)

private theorem largest_changed_class (q r : ChoiceProfile H) {v w : Valuation S}
    (vq : Greedy H v q) (wr : Greedy H w r) (same : ∀ ω s, 0 < q.val ω s ↔ 0 < r.val ω s)
    (d : Valuation S) (order : ∀ (ω : Menu H) (i j : S), q.val ω i < r.val ω i → r.val ω j < q.val ω j → d i < d j)
    (a : S) (changeAt : ∃ ν, q.val ν a ≠ r.val ν a) :
    ∃ i, v i = v a ∧ w i = w a ∧ (∀ ω, r.val ω i ≤ q.val ω i) ∧ ∃ ν, r.val ν i < q.val ν i := by
  classical
  let A := univ.filter (fun i : S => v i = v a ∧ w i = w a ∧ ∃ ν, q.val ν i ≠ r.val ν i)
  have ha : a ∈ A := mem_filter.mpr ⟨mem_univ _,rfl,rfl,changeAt⟩
  obtain ⟨i,hi,hmax⟩ := A.exists_max_image d ⟨a,ha⟩
  obtain ⟨hvi,hwi,ν,hν⟩ := (mem_filter.mp hi).2
  have inc (ω : Menu H) : r.val ω i ≤ q.val ω i := by
    by_contra! dec
    obtain ⟨j,rise⟩ := some_increase q r ω dec
    have pri := (q.nonneg ω i).trans_lt dec
    have pqj := (r.nonneg ω j).trans_lt rise
    have hvij := equal_of_positive vq ((same ω i).mpr pri) pqj
    have hwij := equal_of_positive wr pri ((same ω j).mp pqj)
    have hj : j ∈ A := mem_filter.mpr ⟨mem_univ _,hvij.symm.trans hvi,hwij.symm.trans hwi,ω,rise.ne'⟩
    exact (hmax j hj).not_gt (order ω i j dec rise)
  exact ⟨i,hvi,hwi,inc,ν,lt_of_le_of_ne (inc ν) hν.symm⟩

variable (T : ReducedTree S)

/-- Joint limits use the exact finite branches. -/
def JointCluster {z : ℝ} (v : Valuation S) (q : ChoiceProfile T.support) : Prop :=
  ∃ (b : ℕ → Sensitivity) (u : ℕ → Valuation S), Tendsto b atTop atTop ∧
    (∀ n, IsSVE (shift T z) (b n) (u n)) ∧ Tendsto u atTop (𝓝 v) ∧
    Tendsto (fun n => logitProfile T.support (b n) (u n)) atTop (𝓝 q)

theorem cluster_above (h : Assumptions T) {z : ℝ} (hz : cutoff T h < z) {v : Valuation S}
    {q : ChoiceProfile T.support} (cluster : JointCluster T (z := z) v q) (s : S) : high T h s < v s := by
  obtain ⟨b,u,_,hs,hu,_⟩ := cluster
  have cut := (localCutoff_le T h s).trans_lt ((covarianceCutoff_le_cutoff T h).trans_lt hz)
  apply (assessment_bounds T h s cut 0 v).2.2.trans_le
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_pi_nhds.mp hu s)
  refine .of_forall fun n => ?_
  change alpha T s * (anchor T s + z) + (1-alpha T s)*low T h s ≤ u n s
  rw [congrFun (hs n) s]
  exact (assessment_bounds T h s cut (b n) (u n)).2.1

theorem cluster_eq_of_pattern (h : Assumptions T) {z : ℝ} (hz : cutoff T h < z)
    {v w : Valuation S} {q r : ChoiceProfile T.support}
    (cq : JointCluster T (z := z) v q) (cr : JointCluster T (z := z) w r)
    (same : ∀ ω s, 0 < q.val ω s ↔ 0 < r.val ω s) : v = w ∧ q = r := by
  have vabove := cluster_above T h hz cq
  have wabove := cluster_above T h hz cr
  obtain ⟨b,u,hb,hs,hu,hq⟩ := cq
  obtain ⟨c,x,hc,ht,hx,hr⟩ := cr
  have ve := isVE_of_tendsto_logitProfile (shift T z) hb hs hu hq
  have we := isVE_of_tendsto_logitProfile (shift T z) hc ht hx hr
  obtain ⟨d,hd⟩ := exists_difference_score hq hr
  have ord (ω : Menu T.support) (i j : S) (dec : q.val ω i < r.val ω i) (rise : r.val ω j < q.val ω j) : d i < d j := by
    have ri := (q.nonneg ω i).trans_lt dec
    have qj := (r.nonneg ω j).trans_lt rise
    apply hd ω i j (we.1 ω i ri).1 (ve.1 ω j qj).1
    calc
      _ ≤ r.val ω i * r.val ω j := mul_le_mul_of_nonneg_right dec.le (r.nonneg ω j)
      _ < r.val ω i * q.val ω j := mul_lt_mul_of_pos_left rise ri
      _ = _ := mul_comm _ _
  have reverse (ω : Menu T.support) (i j : S) (a : r.val ω i < q.val ω i) (bb : q.val ω j < r.val ω j) :
      -d i < -d j := neg_lt_neg (ord ω j i bb a)
  have equality : q = r := by
    by_contra different
    have cell : ∃ (ω : Menu T.support) (a : S), q.val ω a ≠ r.val ω a := by
      by_contra! eq
      exact different (Subtype.ext (funext fun ν => funext (eq ν)))
    obtain ⟨ω₀,a,ha⟩ := cell
    obtain ⟨i,hvi,hwi,more,ν₁,str₁⟩ := largest_changed_class q r ve.1 we.1 same d ord a ⟨ω₀,ha⟩
    obtain ⟨j,hwj,hvj,less,ν₂,str₂⟩ := largest_changed_class r q we.1 ve.1 (fun ω s => (same ω s).symm)
      (fun t => -d t) reverse a ⟨ω₀,ha.symm⟩
    have competitive_strict (s : S) (ν : Menu T.support) (mem : s ∈ ν.val) (diff : q.val ν s ≠ r.val ν s) :
        ν ∈ competitive T s := by
      apply competitive_of_ne_singleton T mem
      intro he
      have eq : ν = singletonRow T h s := Subtype.ext he
      exact diff (by simp [eq,single_probability T h])
    have c₁ := competitive_strict i ν₁ (ve.1 ν₁ i ((r.nonneg ν₁ i).trans_lt str₁)).1 str₁.ne'
    have c₂ := competitive_strict j ν₂ (we.1 ν₂ j ((q.nonneg ν₂ j).trans_lt str₂)).1 str₂.ne
    have h₁ := lower_value_of_higher_shares T h ve we i (wabove i) more ν₁ c₁ str₁
    have h₂ := lower_value_of_higher_shares T h we ve j (vabove j) less ν₂ c₂ str₂
    linarith only [h₁,h₂,hvi,hwi,hwj,hvj]
  subst r
  refine ⟨funext (fun s => ?_),rfl⟩
  have hp := ((mass0_pos_iff T _).2 (h.singleton s)).trans_le (singletonMass_le_selection T h q s)
  exact mul_right_cancel₀ hp.ne' ((ve.2 s).trans (we.2 s).symm)

end CQL.HighSingleton
