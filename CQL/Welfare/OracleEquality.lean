module

public import CQL.Welfare.StatisticFlow
public import CQL.Welfare.RankingOracle

/-!
# Strict welfare losses at every finite sensitivity

24 December 2026, Proposition 5(ii), lines 1161–1162 and 1176–1179, and Appendix
F.2(ii), lines 6186–6187 and 6237–6246 (physical PDF pp. 29–30 and 108).
For a general ranking mixture, equality only constrains the rankings of positive
weight. The logit implementation has positive weight on every ranking.
-/

@[expose] public section

noncomputable section

open Set

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]

section Mixture

variable {T : ReducedTree S} {q : ChoiceProfile T.support} {μ : ClassRanking S → ℝ}

/-- The oracle shortfall is an average of nonnegative ranking shortfalls. -/
theorem RankingMixture.coarse_sub_welfare_eq (h : RankingMixture q μ) :
    coarseWelfare T - welfare T q = ∑ r, μ r * (coarseWelfare T - rankingWelfare T r) := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h.1.2, one_mul, h.welfare_eq]

/-- A mixture attains the oracle exactly when each ranking in its support does. -/
theorem RankingMixture.welfare_eq_coarse_iff (h : RankingMixture q μ) :
    welfare T q = coarseWelfare T ↔ ∀ r, 0 < μ r → rankingWelfare T r = coarseWelfare T := by
  have hn (r : ClassRanking S) (_ : r ∈ Finset.univ) :
      0 ≤ μ r * (coarseWelfare T - rankingWelfare T r) :=
    mul_nonneg (h.1.1 r) (sub_nonneg.mpr ((isGreatest_rankingWelfare T).2 (mem_range_self r)))
  rw [eq_comm, ← sub_eq_zero, h.coarse_sub_welfare_eq, Finset.sum_eq_zero_iff_of_nonneg hn]
  constructor
  · intro hz r hr
    exact (sub_eq_zero.mp ((mul_eq_zero.mp (hz r (Finset.mem_univ _))).resolve_left hr.ne')).symm
  · intro he r _
    rcases (h.1.1 r).eq_or_lt with hr | hr
    · rw [← hr, zero_mul]
    · rw [he r hr, sub_self, mul_zero]

/-- A single inferior ranking of positive weight suffices for strict loss. -/
theorem RankingMixture.welfare_lt_coarse_of_pos (h : RankingMixture q μ) {r : ClassRanking S}
    (hr : 0 < μ r) (hsub : rankingWelfare T r < coarseWelfare T) :
    welfare T q < coarseWelfare T :=
  lt_of_le_of_ne h.welfare_le_coarse fun he =>
    hsub.ne ((h.welfare_eq_coarse_iff (T := T)).mp he r hr)

end Mixture

section Logit

variable (T : ReducedTree S) (β : Sensitivity) (z : Valuation S × Valuation S)

/-- F.2, lines 6237–6240. These are the weights of the common ranking mixture
implementing all menus. At β = 0 each underlying exponential rate is one. -/
theorem expectedWelfare_plackettLuce :
    let w := fun s => Real.exp ((β : ℝ) * z.1 s)
    (∀ r, 0 < plackettLuceWeight w r) ∧ (∑ r, plackettLuceWeight w r) = 1 ∧
      expectedWelfare T β z = ∑ r, plackettLuceWeight w r * rankingWelfare T r :=
  ⟨plackettLuceWeight_pos _ (fun _ => Real.exp_pos _),
    sum_plackettLuceWeight _ (fun _ => Real.exp_pos _),
    (logitProfile_rankingMixture T.support β z.1).welfare_eq⟩

theorem expectedWelfare_le_coarse : expectedWelfare T β z ≤ coarseWelfare T :=
  (logitProfile_rankingMixture T.support β z.1).welfare_le_coarse

theorem expectedWelfare_lt_coarse_of_suboptimal {r : ClassRanking S}
    (hsub : rankingWelfare T r < coarseWelfare T) :
    expectedWelfare T β z < coarseWelfare T :=
  (logitProfile_rankingMixture T.support β z.1).welfare_lt_coarse_of_pos
    ((expectedWelfare_plackettLuce T β z).1 r) hsub

/-- At every finite valuation the equality test quantifies over all strict rankings. -/
theorem expectedWelfare_eq_coarse_iff :
    expectedWelfare T β z = coarseWelfare T ↔
      ∀ r r' : ClassRanking S, rankingWelfare T r = rankingWelfare T r' := by
  rw [expectedWelfare, (logitProfile_rankingMixture T.support β z.1).welfare_eq_coarse_iff]
  constructor
  · intro he r r'
    have hpos := (expectedWelfare_plackettLuce T β z).1
    exact (he r (hpos r)).trans (he r' (hpos r')).symm
  · intro htie r _
    obtain ⟨r', hr'⟩ := (isGreatest_rankingWelfare T).1
    exact (htie r r').trans hr'

theorem expectedWelfare_lt_coarse_iff :
    expectedWelfare T β z < coarseWelfare T ↔
      ¬ (∀ r r' : ClassRanking S, rankingWelfare T r = rankingWelfare T r') := by
  rw [← expectedWelfare_eq_coarse_iff T β z]
  exact ⟨fun h => h.ne, lt_of_le_of_ne (expectedWelfare_le_coarse T β z)⟩

end Logit

variable {T : ReducedTree S} {β : Sensitivity} {L : Set (Valuation S × Valuation S)} {a b : ℝ}

/-- F.2(ii). An attained maximum of H equals W at a maximizing state, so the
same sharp equality condition applies to the upper endpoint of H(L). -/
theorem welfareStatistic_max_oracle
    (hD : L ⊆ jointStateDomain S) (hInv : ∀ t ≥ 0, jointFlow T β t '' L = L)
    (hmax : IsGreatest (welfareStatistic '' L) b) :
    b ≤ coarseWelfare T ∧
      (b = coarseWelfare T ↔ ∀ r r' : ClassRanking S, rankingWelfare T r = rankingWelfare T r') := by
  obtain ⟨z, _, rfl⟩ := welfareStatistic_max_mem_expectedWelfare hD hInv hmax
  exact ⟨expectedWelfare_le_coarse T β z, expectedWelfare_eq_coarse_iff T β z⟩

/-- F.2, lines 6240–6243. On the given compact set and at the given sensitivity,
the attained maximum of W strictly bounds both welfare levels away from the oracle. -/
theorem welfareStatistic_strict_oracle
    (hK : IsCompact L) (hD : L ⊆ jointStateDomain S)
    (hInv : ∀ t ≥ 0, jointFlow T β t '' L = L) (hmax : IsGreatest (welfareStatistic '' L) b)
    (hne : ¬ (∀ r r' : ClassRanking S, rankingWelfare T r = rankingWelfare T r')) :
    ∃ B, IsGreatest (expectedWelfare T β '' L) B ∧ b ≤ B ∧ B < coarseWelfare T := by
  obtain ⟨z, hz, rfl⟩ := welfareStatistic_max_mem_expectedWelfare hD hInv hmax
  obtain ⟨p, hp, he⟩ := hK.exists_isMaxOn ⟨z, hz⟩ (continuous_expectedWelfare T β).continuousOn
  refine ⟨expectedWelfare T β p, ⟨mem_image_of_mem _ hp, ?_⟩, he hz,
    (expectedWelfare_lt_coarse_iff T β p).mpr hne⟩
  rintro _ ⟨q, hq, rfl⟩
  exact he hq

/-- F.2, lines 6243–6244. When all the rankings tie, both functions are equal
to the oracle throughout the invariant set, including at the lower endpoint. -/
theorem welfareStatistic_eq_coarse_of_rankings_eq
    (hD : L ⊆ jointStateDomain S) (hInv : ∀ t ≥ 0, jointFlow T β t '' L = L)
    (hmin : IsLeast (welfareStatistic '' L) a) (hmax : IsGreatest (welfareStatistic '' L) b)
    (htie : ∀ r r' : ClassRanking S, rankingWelfare T r = rankingWelfare T r') :
    ∀ z ∈ L, welfareStatistic z = coarseWelfare T ∧ expectedWelfare T β z = coarseWelfare T := by
  have he : ∀ z ∈ L, expectedWelfare T β z = coarseWelfare T :=
    fun z _ => (expectedWelfare_eq_coarse_iff T β z).mpr htie
  exact fun z hz => ⟨(welfareStatistic_const_iff hD hInv hmin hmax _).mpr he z hz, he z hz⟩

end CQL
