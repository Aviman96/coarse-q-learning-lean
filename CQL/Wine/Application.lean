module

public import CQL.Wine.Feedback
public import CQL.Wine.Realization
import Mathlib.Tactic.NormNum

/-!
# Bordeaux and Chianti

December 24, physical pages 18–19, 30–31, 75–76 and 113. These statements
collect the two cases on the same table. See also `table`, `realization`
and `feedback` for Figure 2 and the reversal in conditional experience,
`spectra` for the derivatives, `low_interior_limit` and `low_continuity`
for the branch arguments, and `oracle`, `singleton_shift` and `loss_limits`
for (F.13). The physical statements `physical_convergence`, `low_selection`
and `high_selection` identify the fixed-sensitivity outcomes first.
-/

@[expose] public section
noncomputable section
namespace CQL.Wine
open Filter Set
open scoped Topology

/-- Main text, lines 716–737, and Appendix C.3, (C.7). -/
theorem setup (z : ℝ) (β : Sensitivity) (v : Valuation Label) :
    let q := logit β v {0, 1} 0
    q = (1 + Real.exp (-(β * (v 0 - v 1))))⁻¹ ∧
    assessment (tree z) β v = ![(2*q+z)/(1+q), (1-q+z)/(2-q)] ∧
    (IsSVE (tree z) β v ↔ v = means z q ∧ Root z β q) ∧
    (IsSVE (tree z) β v →
      complexCharacteristicRoots (normalizedJacobian (tree z) β v) =
        {(-1:ℂ), (eigen z β q : ℂ)} ∧
      complexCharacteristicRoots (jointTangentJacobian (tree z) β v) =
        {(-1:ℂ), (eigen z β q : ℂ), -1}) := by
  have he : logit β v {0, 1} 0 = share β v := (share_eq_logit _ _).symm
  dsimp only
  rw [he]
  refine ⟨rfl, assessment_eq _ _ _, ⟨fun h => ⟨(sve_iff _ _ _).mp h, root_of_sve h⟩,
    fun h => (sve_iff _ _ _).mpr h.1⟩, ?_⟩
  exact fun _ => ⟨normalized_roots z β v, tangent_roots z β v⟩

theorem point_convergence (z : ℝ) (β : Sensitivity) : PointConvergent (tree z) β :=
  twoClass_pointConvergent _ _ (by decide)

/-- Every branch on the common tail consists of fixed points of the
original model. Their binary shares order them strictly. -/
theorem low_case :
    ∀ᶠ β : Sensitivity in atTop,
      (∀ v, IsSVE (tree 0) β v ↔ v = chianti β ∨ v = middle β ∨ v = bordeaux β) ∧
      share β (chianti β) < share β (middle β) ∧
      share β (middle β) < share β (bordeaux β) ∧
      chianti β 0 < chianti β 1 ∧ bordeaux β 1 < bordeaux β 0 ∧
      Stable 0 β (chianti β) ∧ Saddle 0 β (middle β) ∧ Stable 0 β (bordeaux β) := by
  filter_upwards [eventually_large] with β h
  exact ⟨low_iff h, (low_order h).1, (low_order h).2,
    (low_rankings h).1, (low_rankings h).2, low_dynamics h⟩

/-- At every finite sensitivity, including zero, the entire normalized
and relative joint spectra lie in the open left half-plane. -/
theorem high_case (β : Sensitivity) :
    (∀ v, IsSVE (tree (11/3)) β v ↔ v = high β) ∧
    (∀ w ∈ complexCharacteristicRoots (normalizedJacobian (tree (11/3)) β (high β)), w.re < 0) ∧
    (∀ w ∈ complexCharacteristicRoots (jointTangentJacobian (tree (11/3)) β (high β)), w.re < 0) ∧
    Stable (11/3) β (high β) ∧
    GloballyAsymptoticallyStable univ (IsNormalizedTrajectoryOn (tree (11/3)) β) (high β) ∧
    GloballyAsymptoticallyStable (jointStateDomain Label) (IsJointTrajectoryOn (tree (11/3)) β)
      (high β, propensity (tree (11/3)) β (high β)) := by
  have hn := (high_eigen β).1.trans_lt (by norm_num : (-1:ℝ) < 0)
  refine ⟨high_iff β, ?_, ?_, high_dynamics β⟩
  · rw [normalized_roots]
    intro w hw
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · norm_num
    · exact hn
  · rw [tangent_roots]
    intro w hw
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · norm_num
    · exact hn
    · norm_num

theorem high_continuous : Continuous high := by
  apply continuous_iff_continuousAt.mpr
  intro β
  have ht : Tendsto highShare (𝓝 β) (𝓝 (highShare β)) := by
    apply tendsto_of_subseq_tendsto
    intro b hb
    obtain ⟨r,hr,φ,hφ,hp⟩ := isCompact_Icc.tendsto_subseq (x := highShare ∘ b)
      (fun n => Ioo_subset_Icc_self (high_root (b n)).mem)
    have h := root_closed (hb.comp hφ.tendsto_atTop) hp hr
      (Eventually.of_forall fun n => high_root (b (φ n)))
    rw [high_root_unique h (high_root β)] at hp
    exact ⟨φ,hp⟩
  exact (means_continuous _ (Ioo_subset_Icc_self (high_root β).mem)).tendsto.comp ht

private theorem limit_sve {z : ℝ} {p : Sensitivity → Valuation Label} {v : Valuation Label}
    (he : ∀ᶠ β in atTop, IsSVE (tree z) β (p β)) (ht : Tendsto p atTop (𝓝 v)) :
    IsLSVE (tree z) v := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp he
  let b (n : ℕ) : Sensitivity := a + n
  have hb : Tendsto b atTop atTop := tendsto_atTop_mono
    (fun n : ℕ => show (n : Sensitivity) ≤ a + n from le_add_of_nonneg_left zero_le)
    tendsto_natCast_atTop_atTop
  exact ⟨b, p ∘ b, hb, fun n => ha _ (le_add_of_nonneg_right zero_le), ht.comp hb⟩

theorem limiting_equilibria :
    IsLSVE (tree 0) ![0,1/2] ∧ IsLSVE (tree 0) ![1,0] ∧
    IsLSVE (tree 0) (fun _ => 1 - 1 / Real.sqrt 3) ∧
    IsLSVE (tree (11/3)) (fun _ => 3) :=
  ⟨limit_sve (eventually_large.mono fun _ h => (low_sve h).1) low_limits.1,
    limit_sve (eventually_large.mono fun _ h => (low_sve h).2.2) low_limits.2.2,
    limit_sve (eventually_large.mono fun _ h => (low_sve h).2.1) low_limits.2.1,
    limit_sve (Eventually.of_forall high_sve) high_limits.1⟩

/-- Fixed-policy comparison at arbitrary z and the two selected limits.
In `Outcome` the quantity inside each outer limit is the long-run
shortfall of the physical average on the specified branch. -/
theorem welfare_comparison :
    (∀ z p, welfare (tree z) p = (1 + p.val pair 0 + 2*z) / 3 ∧
      coarseWelfare (tree z) = (2 + 2*z) / 3 ∧
      coarseWelfare (tree z) - welfare (tree z) p = (1 - p.val pair 0) / 3) ∧
    Tendsto (fun β => equilibriumLoss 0 β (chianti β)) atTop (𝓝 (1/3)) ∧
    Tendsto (fun β => equilibriumLoss (11/3) β (high β)) atTop (𝓝 (1/9)) :=
  ⟨fun z p => ⟨welfare_eq z p, coarse_eq z, loss_eq z p⟩, loss_limits⟩

end CQL.Wine
