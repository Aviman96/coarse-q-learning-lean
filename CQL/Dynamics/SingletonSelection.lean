module

public import CQL.Equilibrium.SingletonClusterComparison
public import CQL.Dynamics.HighSingletonClusters

/-! The selected limit in the monotone full-menu case of D.5, by a direct
comparison of the grand-menu purchase probabilities of any two cluster points.
No tameness or definability result is required in this domain. -/
@[expose] public section
noncomputable section

open Finset Filter
open scoped Topology
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

private structure ClusterProperties (h : Assumptions T) {m : ℝ} (full : MonotoneMenus T m)
    (z : ℝ) (v : Valuation S) (q : ChoiceProfile T.support) : Prop where
  equilibrium : IsVE (shift T z) v q
  equal : ∀ i j, v i = v j
  above : ∀ i, high T h i < v i
  positive : ∀ (ω : Menu T.support) (s : S), s ∈ ω.val → 0 < q.val ω s
  odds : GrandOdds T full q

private theorem clusterProperties (h : Assumptions T) {m z : ℝ} (full : MonotoneMenus T m)
    (hz : cutoff T h < z) (hg : 2*magnitude T/m^2 < z)
    {b : ℕ → Sensitivity} {u : ℕ → Valuation S} {v : Valuation S} {q : ChoiceProfile T.support}
    (hb : Tendsto b atTop atTop) (hs : ∀ n, IsSVE (shift T z) (b n) (u n))
    (hu : Tendsto u atTop (𝓝 v)) (hq : Tendsto (fun n => logitProfile T.support (b n) (u n)) atTop (𝓝 q)) :
    ClusterProperties T h full z v q := by
  have eq := isVE_of_tendsto_logitProfile (shift T z) hb hs hu hq
  refine ⟨eq,all_equal T h full hg eq,?_,cluster_positive T h full hg hb hs hu hq,grandOdds_of_limit T full hq⟩
  intro s
  have cut := (localCutoff_le T h s).trans_lt ((covarianceCutoff_le_cutoff T h).trans_lt hz)
  have strict := (assessment_bounds T h s cut 0 v).2.2
  apply strict.trans_le
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_pi_nhds.mp hu s)
  refine .of_forall fun n => ?_
  change alpha T s * (anchor T s + z) + (1-alpha T s)*low T h s ≤ u n s
  rw [congrFun (hs n) s]
  exact (assessment_bounds T h s cut (b n) (u n)).2.1

private theorem cluster_eq (h : Assumptions T) {m z : ℝ} (full : MonotoneMenus T m)
    {v w : Valuation S} {q r : ChoiceProfile T.support}
    (left : ClusterProperties T h full z v q) (right : ClusterProperties T h full z w r) : v = w ∧ q = r := by
  let G := grand T full
  have qp (s : S) := left.positive G s (mem_univ _)
  have rp (s : S) := right.positive G s (mem_univ _)
  have same : q.val G = r.val G := by
    by_contra dif
    obtain ⟨i,hi,hall⟩ := improved_class T full q r left.odds right.odds qp rp dif
    obtain ⟨j,hj,hall'⟩ := improved_class T full r q right.odds left.odds rp qp (Ne.symm dif)
    have hg (s : S) : G ∈ competitive T s :=
      (mem_competitive T).2 ⟨mem_univ _,by change 2 ≤ #(univ : Finset S); simpa using h.two⟩
    have low := lower_value_of_higher_shares T h left.equilibrium right.equilibrium i (right.above i) hall G (hg i) hi
    have high' := lower_value_of_higher_shares T h right.equilibrium left.equilibrium j (left.above j) hall' G (hg j) hj
    linarith only [low,high',left.equal i j,right.equal i j]
  have qr : q = r := by
    apply Subtype.ext
    funext ω s
    by_cases hs : s ∈ ω.val
    · rw [grand_formula T full q left.odds qp ω s hs,grand_formula T full r right.odds rp ω s hs]
      change q.val G s / ∑ t ∈ ω.val,q.val G t = r.val G s / ∑ t ∈ ω.val,r.val G t
      rw [same]
    · rw [q.of_notMem ω hs,r.of_notMem ω hs]
  subst r
  refine ⟨funext (fun s => ?_),rfl⟩
  have hd := ((mass0_pos_iff T _).2 (h.singleton s)).trans_le (singletonMass_le_selection T h q s)
  exact mul_right_cancel₀ hd.ne' ((left.equilibrium.2 s).trans (right.equilibrium.2 s).symm)

/-- D.5.p2–p3: the unique SVE path and entire profile converge at the joint
cutoff, all the limiting valuations are equal, and every available entry is positive. -/
theorem full_support_limit (h : Assumptions T) {m z : ℝ} (full : MonotoneMenus T m)
    (hz : max (cutoff T h) (2*magnitude T/m^2) < z) :
    ∃ (path : Sensitivity → Valuation S) (v : Valuation S) (q : ChoiceProfile T.support),
      (∀ β u, IsSVE (shift T z) β u ↔ u = path β) ∧ Tendsto path atTop (𝓝 v) ∧
      Tendsto (fun β => logitProfile T.support β (path β)) atTop (𝓝 q) ∧
      IsVE (shift T z) v q ∧ (∀ i j, v i = v j) ∧ ∀ ω s, s ∈ ω.val → 0 < q.val ω s := by
  obtain ⟨hc,hg⟩ := max_lt_iff.mp hz
  let path := branch T h hc
  have hs (β : Sensitivity) : IsSVE (shift T z) β (path β) := (isSVE_iff_branch T h hc β _).2 rfl
  let b₀ : ℕ → Sensitivity := fun n => n
  have hb₀ : Tendsto b₀ atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨φ,v,q,hφ,hv,hq,_,_⟩ := exists_mixed_subsequence T h hc hb₀
  have main := clusterProperties T h full hc hg (hb₀.comp hφ.tendsto_atTop) (fun n => hs (b₀ (φ n))) hv hq
  have joint : Tendsto (fun β => (path β, logitProfile T.support β (path β))) atTop (𝓝 (v,q)) := by
    apply tendsto_of_subseq_tendsto
    intro b hb
    obtain ⟨ψ,w,r,hψ,hw,hr,_,_⟩ := exists_mixed_subsequence T h hc hb
    have other := clusterProperties T h full hc hg (hb.comp hψ.tendsto_atTop) (fun n => hs (b (ψ n))) hw hr
    obtain ⟨rfl,rfl⟩ := cluster_eq T h full main other
    exact ⟨ψ,hw.prodMk_nhds hr⟩
  exact ⟨path,v,q,isSVE_iff_branch T h hc,(continuous_fst.tendsto _).comp joint,
    (continuous_snd.tendsto _).comp joint,main.equilibrium,main.equal,main.positive⟩

end CQL.HighSingleton
