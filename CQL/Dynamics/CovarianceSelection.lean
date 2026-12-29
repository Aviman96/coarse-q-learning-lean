module

public import CQL.Dynamics.HighSingletonSelection
import all CQL.Equilibrium.HighSingletonPattern
import all CQL.Dynamics.HighSingletonSelection

/-!
# Transport of the finite-pattern argument under the covariance cutoff alone

24 December, D.4, lines 4331–4373. The continuous branch and compact
selection argument of November need only z > z_cov. We reuse the original
private comparison and support-pattern helpers. The old exported results
retain their original hypotheses. No mixing or genericity claim enters here.
-/

@[expose] public section
noncomputable section

open Finset Filter Set
open scoped Topology
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem covariance_cluster_above (h : Assumptions T) {z : ℝ} (hz : covarianceCutoff T h < z) {v : Valuation S}
    {q : ChoiceProfile T.support} (cluster : JointCluster T (z := z) v q) (s : S) : high T h s < v s := by
  obtain ⟨b,u,_,hs,hu,_⟩ := cluster
  have cut := (localCutoff_le T h s).trans_lt hz
  apply (assessment_bounds T h s cut 0 v).2.2.trans_le
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_pi_nhds.mp hu s)
  refine .of_forall fun n => ?_
  change alpha T s * (anchor T s + z) + (1-alpha T s)*low T h s ≤ u n s
  rw [congrFun (hs n) s]
  exact (assessment_bounds T h s cut (b n) (u n)).2.1

theorem covariance_cluster_eq_of_pattern (h : Assumptions T) {z : ℝ} (hz : covarianceCutoff T h < z)
    {v w : Valuation S} {q r : ChoiceProfile T.support}
    (cq : JointCluster T (z := z) v q) (cr : JointCluster T (z := z) w r)
    (same : ∀ ω s, 0 < q.val ω s ↔ 0 < r.val ω s) : v = w ∧ q = r := by
  have vabove := covariance_cluster_above T h hz cq
  have wabove := covariance_cluster_above T h hz cr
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

/-- The unique finite-sensitivity solution under the common covariance bound. -/
def covarianceBranch (h : Assumptions T) {z : ℝ} (hz : covarianceCutoff T h < z)
    (β : Sensitivity) : Valuation S :=
  (covarianceOnBox T h hz β).existsUnique_isSVE.choose

theorem isSVE_iff_covarianceBranch (h : Assumptions T) {z : ℝ} (hz : covarianceCutoff T h < z)
    (β : Sensitivity) (u : Valuation S) :
    IsSVE (shift T z) β u ↔ u = covarianceBranch T h hz β := by
  have he := (covarianceOnBox T h hz β).existsUnique_isSVE.choose_spec
  exact ⟨he.2 u, fun eq => eq ▸ he.1⟩

theorem continuous_covarianceBranch (h : Assumptions T) {z : ℝ} (hz : covarianceCutoff T h < z) :
    Continuous (covarianceBranch T h hz) := by
  apply continuous_iff_continuousAt.mpr
  intro β
  apply tendsto_of_subseq_tendsto
  intro b hb
  have sve (i : ℕ) := (isSVE_iff_covarianceBranch T h hz (b i) _).2 rfl
  have box (i : ℕ) := sveSet_subset_payoffBox (shift T z) (b i) (sve i)
  obtain ⟨v,_,φ,hφ,hu⟩ := (isCompact_payoffBox (shift T z)).tendsto_subseq box
  have hv := isSVE_of_tendsto (shift T z) (hb.comp hφ.tendsto_atTop) hu (fun n => sve (φ n))
  rw [(isSVE_iff_covarianceBranch T h hz β v).1 hv] at hu
  exact ⟨φ,hu⟩

/-- Compact connected cluster set and injectivity into finitely many positive
support patterns give convergence of the entire joint path. -/
theorem selected_of_covariance (h : Assumptions T) {z : ℝ} (hz : covarianceCutoff T h < z) :
    ∃ (path : Sensitivity → Valuation S) (v : Valuation S) (q : ChoiceProfile T.support),
      (∀ β u, IsSVE (shift T z) β u ↔ u = path β) ∧ Tendsto path atTop (𝓝 v) ∧
      Tendsto (fun β => logitProfile T.support β (path β)) atTop (𝓝 q) ∧
      IsVE (shift T z) v q ∧ JointCluster T (z := z) v q := by
  let E := Valuation S × ChoiceProfile T.support
  let F : Sensitivity → E := fun β => (covarianceBranch T h hz β,logitProfile T.support β (covarianceBranch T h hz β))
  let Z : ℝ → E := F ∘ Real.toNNReal
  let K : Set E := payoffBox (shift T z) ×ˢ univ
  have finiteSVE (β : Sensitivity) := (isSVE_iff_covarianceBranch T h hz β _).2 rfl
  have hK : IsCompact K := (isCompact_payoffBox (shift T z)).prod (isCompact_univ (X := ChoiceProfile T.support))
  have inK : ∀ᶠ t in atTop, Z t ∈ K :=
    .of_forall fun t => ⟨sveSet_subset_payoffBox _ _ (finiteSVE t.toNNReal),trivial⟩
  have cb := continuous_covarianceBranch T h hz
  have cF : Continuous F := cb.prodMk ((continuous_logitProfile_joint T.support).comp (cb.prodMk continuous_id))
  have connected := isConnected_realTimeLimits hK inK (cF.comp continuous_real_toNNReal).continuousOn
  have cluster (p : E) (hp : p ∈ realTimeLimits Z) : JointCluster T (z := z) p.1 p.2 := by
    obtain ⟨t,ht,hl⟩ := hp
    exact ⟨fun n => (t n).toNNReal,fun n => covarianceBranch T h hz (t n).toNNReal,Real.tendsto_toNNReal_atTop.comp ht,
      fun n => finiteSVE _, (continuous_fst.tendsto p).comp hl,(continuous_snd.tendsto p).comp hl⟩
  have inj : Set.InjOn (fun p : E => pattern T p.2) (realTimeLimits Z) := by
    intro x hx y hy he
    have same (ω : Menu T.support) (s : S) : 0 < x.2.val ω s ↔ 0 < y.2.val ω s := by
      have hh := Finset.ext_iff.mp he (ω,s)
      simpa only [pattern,Finset.mem_filter,Finset.mem_univ,true_and] using hh
    obtain ⟨hv,hq⟩ := covariance_cluster_eq_of_pattern T h hz (cluster x hx) (cluster y hy) same
    exact Prod.ext hv hq
  have finite : (realTimeLimits Z).Finite := Set.Finite.of_finite_image (Set.toFinite _) inj
  have only : (realTimeLimits Z).Subsingleton :=
    (realTimeLimits Z).subsingleton_or_nontrivial.resolve_right fun hn => (connected.2.infinite_of_nontrivial hn) finite
  obtain ⟨p,hp⟩ := connected.1
  have hl : Tendsto Z atTop (𝓝 p) := hK.tendsto_nhds_of_unique_mapClusterPt inK
    (fun x _ hx => only (mem_realTimeLimits_iff_mapClusterPt.mpr hx) hp)
  have fLimit : Tendsto F atTop (𝓝 p) := by
    have he := hl.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    simpa [Z,Function.comp_def] using he
  have hc := cluster p hp
  obtain ⟨b,u,hb,hs,hu,hq⟩ := hc
  have hv := isVE_of_tendsto_logitProfile (shift T z) hb hs hu hq
  exact ⟨covarianceBranch T h hz,p.1,p.2,isSVE_iff_covarianceBranch T h hz,
    (continuous_fst.tendsto p).comp fLimit,(continuous_snd.tendsto p).comp fLimit,hv,cluster p hp⟩

end CQL.HighSingleton
