module

public import CQL.Equilibrium.Elementary
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Equilibria at high sensitivity

Appendix B.1(ii), lines 748–753 and 810–820 (PDF pp. 56–57).
Both valuations and profiles vary at a fixed tree. Balance is passed to the
limit before dividing by any class's selection frequency.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

omit [Fintype S] in
/-- The probability of a class is bounded by its odds against any available rival. -/
theorem logit_le_exp_gap (b : Sensitivity) (v : Valuation S) {ω : Finset S}
    (s : S) {r : S} (hr : r ∈ ω) : logit b v ω s ≤ Real.exp (b * (v s - v r)) := by
  by_cases hs : s ∈ ω
  · rw [logit_of_mem _ _ hs, mul_sub, Real.exp_sub]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
      (Finset.single_le_sum (fun j _ => (Real.exp_pos ((b : ℝ) * v j)).le) hr)
  · rw [logit_of_notMem _ _ hs]
    exact (Real.exp_pos _).le

omit [Fintype S] in
/-- Even when scores vary with sensitivity, a class strictly below a rival in
    the limit has vanishing probability in their common menu. -/
theorem tendsto_logit_zero_of_lt {b : ℕ → Sensitivity} {u : ℕ → Valuation S}
    {v : Valuation S} (hb : Tendsto b atTop atTop) (hu : Tendsto u atTop (𝓝 v))
    {ω : Finset S} {s r : S} (hr : r ∈ ω) (hgap : v s < v r) :
    Tendsto (fun n => logit (b n) (u n) ω s) atTop (𝓝 0) := by
  have hdiff := (tendsto_pi_nhds.mp hu s).sub (tendsto_pi_nhds.mp hu r)
  have hprod := (NNReal.tendsto_coe_atTop.2 hb).atTop_mul_neg (sub_neg.2 hgap) hdiff
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp hprod) (fun n => logit_nonneg (b n) (u n) ω s)
    (fun n => logit_le_exp_gap (b n) (u n) s hr)

/-- Every joint limit of finite SVE valuations and profiles is an ordinary VE pair. -/
theorem isVE_of_tendsto_logitProfile {b : ℕ → Sensitivity} {u : ℕ → Valuation S}
    {v : Valuation S} {q : ChoiceProfile T.support} (hb : Tendsto b atTop atTop)
    (hSVE : ∀ n, IsSVE T (b n) (u n)) (hu : Tendsto u atTop (𝓝 v))
    (hq : Tendsto (fun n => logitProfile T.support (b n) (u n)) atTop (𝓝 q)) : IsVE T v q := by
  constructor
  · intro ω s hs
    refine ⟨by_contra (fun hn => hs.ne' (q.of_notMem ω hn)), fun r hr => ?_⟩
    by_contra! hgap
    have hentry := ((continuous_choiceProfile_entry ω s).tendsto q).comp hq
    exact hs.ne' (tendsto_nhds_unique hentry (tendsto_logit_zero_of_lt hb hu hr hgap))
  · intro s
    apply tendsto_nhds_unique_of_forall
      ((tendsto_pi_nhds.mp hu s).mul (((continuous_selectionMass_profile T s).tendsto q).comp hq))
      (((continuous_profileRewardMass_profile T s).tendsto q).comp hq)
    intro n
    calc
      u n s * propensity T (b n) (u n) s =
          assessment T (b n) (u n) s * propensity T (b n) (u n) s := by
            rw [congrFun (hSVE n) s]
      _ = rewardMass T (b n) (u n) s := assessment_mul_propensity T _ _ s

/-- A single subsequence gives a limiting valuation and a feasible profile on every menu. -/
theorem exists_subseq_isLSVE_isVE {b : ℕ → Sensitivity} {u : ℕ → Valuation S}
    (hb : Tendsto b atTop atTop) (hSVE : ∀ n, IsSVE T (b n) (u n)) :
    ∃ (φ : ℕ → ℕ) (v : Valuation S) (q : ChoiceProfile T.support), StrictMono φ ∧
      Tendsto (u ∘ φ) atTop (𝓝 v) ∧
      Tendsto (fun k => logitProfile T.support (b (φ k)) (u (φ k))) atTop (𝓝 q) ∧
      IsLSVE T v ∧ IsVE T v q := by
  let z (n : ℕ) := (u n, logitProfile T.support (b n) (u n))
  have hK := (isCompact_payoffBox T).prod (isCompact_univ (X := ChoiceProfile T.support))
  have hz (n : ℕ) : z n ∈ payoffBox T ×ˢ univ := ⟨sveSet_subset_payoffBox T _ (hSVE n), trivial⟩
  obtain ⟨⟨v,q⟩, _, φ, hφ, h⟩ := hK.tendsto_subseq hz
  have hb' := hb.comp hφ.tendsto_atTop
  have huv : Tendsto (u ∘ φ) atTop (𝓝 v) := (continuous_fst.tendsto (v, q)).comp h
  have hq : Tendsto (fun k => logitProfile T.support (b (φ k)) (u (φ k))) atTop (𝓝 q) :=
    (continuous_snd.tendsto (v, q)).comp h
  exact ⟨φ, v, q, hφ, huv, hq, ⟨b ∘ φ, u ∘ φ, hb', fun k => hSVE (φ k), huv⟩,
    isVE_of_tendsto_logitProfile T hb' (fun k => hSVE (φ k)) huv hq⟩

theorem lsveSet_subset_veSet : lsveSet T ⊆ veSet T := by
  rintro v ⟨b, u, hb, hSVE, hu⟩
  obtain ⟨q, φ, hφ, hq⟩ := CompactSpace.tendsto_subseq (fun n => logitProfile T.support (b n) (u n))
  exact ⟨q, isVE_of_tendsto_logitProfile T (hb.comp hφ.tendsto_atTop) (fun n => hSVE (φ n))
    (hu.comp hφ.tendsto_atTop) hq⟩

/-- Greedy profiles and the multiplied balance equations are closed in the ambient valuation space. -/
theorem isClosed_vePairs : IsClosed {z : Valuation S × ChoiceProfile T.support | IsVE T z.1 z.2} := by
  apply IsSeqClosed.isClosed
  intro z p hZ hp
  have hv := (continuous_fst.tendsto p).comp hp
  have hq := (continuous_snd.tendsto p).comp hp
  constructor
  · intro ω s hs
    refine ⟨by_contra (fun hn => hs.ne' (p.2.of_notMem ω hn)), fun r hr => ?_⟩
    have he := ((continuous_choiceProfile_entry ω s).tendsto _).comp hq
    apply le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp hv r) (tendsto_pi_nhds.mp hv s)
    exact (he.eventually_const_lt hs).mono fun n hn => ((hZ n).1 ω s hn).2 r hr
  · intro s
    exact tendsto_nhds_unique_of_forall
      ((tendsto_pi_nhds.mp hv s).mul (((continuous_selectionMass_profile T s).tendsto _).comp hq))
      (((continuous_profileRewardMass_profile T s).tendsto _).comp hq) (fun n => (hZ n).2 s)

theorem isClosed_veSet : IsClosed (veSet T) := by
  have hi := isClosedMap_fst_of_compactSpace _ (isClosed_vePairs T)
  convert hi using 1
  ext v
  exact ⟨fun ⟨q, hq⟩ => ⟨(v, q), hq, rfl⟩, fun ⟨⟨_, q⟩, hq, rfl⟩ => ⟨q, hq⟩⟩

/-- The manuscript's closed-tail description, with positive thresholds and weak tail bounds. -/
theorem lsveSet_eq_iInter_closure : lsveSet T = ⋂ B : {b : Sensitivity // 0 < b},
    closure (⋃ (b : Sensitivity) (_ : B.val ≤ b), sveSet T b) := by
  ext v
  constructor
  · rintro ⟨b, u, hb, hSVE, hu⟩
    refine mem_iInter.2 fun B => mem_closure_of_tendsto hu ?_
    filter_upwards [hb.eventually_ge_atTop B.val] with n hn
    exact mem_iUnion.2 ⟨b n, mem_iUnion.2 ⟨hn, hSVE n⟩⟩
  · intro hv
    have near (n : ℕ) : ∃ (b : Sensitivity) (u : Valuation S), n ≤ b ∧
        IsSVE T b u ∧ dist v u < 1 / ((n : ℝ) + 1) := by
      let B : {b : Sensitivity // 0 < b} := ⟨n + 1, by positivity⟩
      obtain ⟨u, hu, hd⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hv B)
        (1 / ((n : ℝ) + 1)) (by positivity)
      obtain ⟨b, hub⟩ := mem_iUnion.1 hu
      obtain ⟨hb, hSVE⟩ := mem_iUnion.1 hub
      exact ⟨b, u, (le_add_of_nonneg_right zero_le_one).trans hb, hSVE, hd⟩
    choose b u hb hSVE hd using near
    refine ⟨b, u, tendsto_atTop_mono hb tendsto_natCast_atTop_atTop, hSVE, ?_⟩
    apply tendsto_iff_dist_tendsto_zero.2
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).le.trans (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat

theorem lsveSet_subset_payoffBox : lsveSet T ⊆ payoffBox T := by
  rintro v ⟨b, u, _, hSVE, hu⟩
  exact (isCompact_payoffBox T).isClosed.mem_of_tendsto hu
    (.of_forall fun n => sveSet_subset_payoffBox T _ (hSVE n))

theorem isClosed_lsveSet : IsClosed (lsveSet T) := by
  rw [lsveSet_eq_iInter_closure T]
  exact isClosed_iInter fun _ => isClosed_closure

theorem isCompact_lsveSet : IsCompact (lsveSet T) :=
  (isCompact_payoffBox T).of_isClosed_subset (isClosed_lsveSet T) (lsveSet_subset_payoffBox T)

/-- The limit set is inhabited exactly when finite fibers occur cofinally. -/
theorem lsveSet_nonempty_iff : (lsveSet T).Nonempty ↔
    ∀ B : Sensitivity, ∃ b : Sensitivity, B ≤ b ∧ (sveSet T b).Nonempty := by
  constructor
  · rintro ⟨v, b, u, hb, hSVE, _⟩ B
    obtain ⟨n, hn⟩ := (hb.eventually_ge_atTop B).exists
    exact ⟨b n, hn, u n, hSVE n⟩
  · intro h
    choose b hb u hu using fun n : ℕ => h n
    obtain ⟨v, _, φ, hφ, hv⟩ := (isCompact_payoffBox T).tendsto_subseq
      (fun n => sveSet_subset_payoffBox T _ (hu n))
    have hb' := tendsto_atTop_mono hb tendsto_natCast_atTop_atTop
    exact ⟨v, b ∘ φ, u ∘ φ, hb'.comp hφ.tendsto_atTop, fun k => hu (φ k), hv⟩

/-- A common threshold works for every equilibrium of every larger finite sensitivity. -/
theorem eventually_near_lsveSet (ε : ℝ) (hε : 0 < ε) :
    ∃ B : Sensitivity, ∀ b ≥ B, ∀ v ∈ sveSet T b, ∃ w ∈ lsveSet T, dist v w < ε := by
  by_contra! h
  choose b hb u hu hfar using fun n : ℕ => h n
  obtain ⟨v, _, φ, hφ, hv⟩ := (isCompact_payoffBox T).tendsto_subseq
    (fun n => sveSet_subset_payoffBox T _ (hu n))
  have hb' := tendsto_atTop_mono hb tendsto_natCast_atTop_atTop
  have hL : v ∈ lsveSet T := ⟨b ∘ φ, u ∘ φ, hb'.comp hφ.tendsto_atTop, fun k => hu (φ k), hv⟩
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.1 hv ε hε).exists
  exact (hfar (φ k) v hL).not_gt hk

/-- For any closed target, containment of every limiting SVE is equivalent to uniform
    approximation of all large-sensitivity fibers. For ordinary VE use `isClosed_veSet`. -/
theorem lsveSet_subset_iff_eventually_near {A : Set (Valuation S)} (hA : IsClosed A) :
    lsveSet T ⊆ A ↔ ∀ ε : ℝ, 0 < ε → ∃ B : Sensitivity, ∀ b ≥ B,
      ∀ v ∈ sveSet T b, ∃ w ∈ A, dist v w < ε := by
  constructor
  · intro h ε hε
    obtain ⟨B, hB⟩ := eventually_near_lsveSet T ε hε
    refine ⟨B, fun b hb v hv => ?_⟩
    obtain ⟨w, hw, hd⟩ := hB b hb v hv
    exact ⟨w, h hw, hd⟩
  · rintro h v ⟨b, u, hb, hSVE, hu⟩
    rw [← hA.closure_eq]
    apply Metric.mem_closure_iff.2
    intro ε hε
    obtain ⟨B, hB⟩ := h (ε / 2) (half_pos hε)
    obtain ⟨n, hn, hd⟩ := ((hb.eventually_ge_atTop B).and
      (Metric.tendsto_nhds.1 hu (ε / 2) (half_pos hε))).exists
    obtain ⟨w, hw, hd'⟩ := hB _ hn _ (hSVE n)
    refine ⟨w, hw, (dist_triangle v (u n) w).trans_lt ?_⟩
    rw [dist_comm v (u n)]
    exact (add_lt_add hd hd').trans_eq (add_halves ε)

/-- The ordinary-VE neighborhood version in Main Theorem 1. -/
theorem eventually_near_veSet (ε : ℝ) (hε : 0 < ε) :
    ∃ B : Sensitivity, ∀ b ≥ B, ∀ v ∈ sveSet T b, ∃ w ∈ veSet T, dist v w < ε :=
  (lsveSet_subset_iff_eventually_near T (isClosed_veSet T)).1 (lsveSet_subset_veSet T) ε hε

/-- The one-sided supremum distance of B.1(ii) for inhabited finite fibers. -/
theorem tendsto_sSup_infDist_lsveSet (hfin : ∀ b : Sensitivity, (sveSet T b).Nonempty) :
    Tendsto (fun b : Sensitivity => sSup ((fun v : Valuation S =>
      Metric.infDist v (lsveSet T)) '' sveSet T b)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨B, hB⟩ := eventually_near_lsveSet T (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop B] with b hb
  let A := (fun v : Valuation S => Metric.infDist v (lsveSet T)) '' sveSet T b
  have hA : A.Nonempty := (hfin b).image _
  have hbound : ∀ a ∈ A, a ≤ ε / 2 := by
    rintro a ⟨v, hv, rfl⟩
    obtain ⟨w, hw, hd⟩ := hB b hb v hv
    exact (Metric.infDist_le_dist_of_mem hw).trans hd.le
  have hpos : 0 ≤ sSup A := by
    obtain ⟨v, hv⟩ := hfin b
    exact Metric.infDist_nonneg.trans (le_csSup ⟨ε / 2, hbound⟩ (mem_image_of_mem _ hv))
  change dist (sSup A) 0 < ε
  rw [Real.dist_0_eq_abs, abs_of_nonneg hpos]
  exact (csSup_le hA hbound).trans_lt (half_lt_self hε)

end CQL
