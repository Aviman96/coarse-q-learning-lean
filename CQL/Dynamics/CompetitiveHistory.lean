module

public import CQL.Dynamics.CompetitiveVariance
public import CQL.Dynamics.JointHistoryIntegral

/-!
# Supported histories on a compact invariant joint set

The marginal observations are recovered on the entire set from its
complete histories. There is no assumption of a chosen lift of the
starting data. All coordinates with a positive logit stay strictly positive.
-/

@[expose] public section
noncomputable section
namespace CQL.Competitive
open Regularity Set Filter
variable {S : Type*} [Fintype S] [DecidableEq S]
local notation "E" => Valuation S × Valuation S
variable {T : ReducedTree S} {β : Sensitivity} {K : Set (Valuation S × Valuation S)}
  (hK : IsJointChainSet T β K) {p : Valuation S × Valuation S}
  {b : S → ℝ} {e : Valuation S × Valuation S → ℝ}

theorem residual_zero (hc : ContinuousOn e K) (hr : hK.HasRate e (fun z => -e z))
    (hp : p ∈ K) : e p = 0 := by
  obtain ⟨x,hx,hmin⟩ := hK.compact.exists_isMinOn hK.nonempty hc
  obtain ⟨y,hy,hmax⟩ := hK.compact.exists_isMaxOn hK.nonempty hc
  have hn : hK.HasRate (fun z => -e z) (fun z => - -e z) :=
    fun z hz t => (hr z hz t).neg
  exact le_antisymm ((hmax hp).trans_eq (neg_eq_zero.mp (neg_eq_zero.mp
    (hn.eq_zero hy fun _ ha => neg_le_neg (hmax ha)))))
    ((neg_eq_zero.mp (hr.eq_zero hx hmin)).symm.trans_le (hmin hp))

def history (z : E) : RawProfile T.support :=
  fun ω i => hK.past (fun u => policy T β u.1 ω i) z

theorem history_cont (ω : Menu T.support) (i : S) :
    ContinuousOn (fun z => history hK z ω i) K :=
  hK.continuousOn_past ((policy_cont T β ω i).comp continuous_fst).continuousOn

theorem history_pos (hp : p ∈ K) : Positive (history hK p) :=
  fun ω i hi => hK.past_pos ((policy_cont T β ω i).comp continuous_fst).continuousOn
    (fun z _ => policy_pos T β z.1 ω i hi) hp

def change (z : E) : RawProfile T.support := policy T β z.1 - history hK z

theorem history_rate (ω : Menu T.support) (i : S) :
    hK.HasRate (fun z => history hK z ω i) (fun z => change hK z ω i) :=
  hK.rate_past ((policy_cont T β ω i).comp continuous_fst).continuousOn

theorem history_sum (hp : p ∈ K) (ω : Menu T.support) :
    ∑ i ∈ ω.val, history hK p ω i = 1 := by
  apply sub_eq_zero.mp
  refine residual_zero hK (e := fun z => (∑ i ∈ ω.val, history hK z ω i) - 1)
    ((continuousOn_finsetSum _ (fun i _ => history_cont hK ω i)).sub continuousOn_const) ?_ hp
  intro z hz t
  apply ((HasDerivAt.fun_sum (u := ω.val) fun i _ =>
    history_rate hK ω i z hz t).sub_const 1).congr_deriv
  simp only [change,Pi.sub_apply,Finset.sum_sub_distrib,policy_sum,neg_sub]

theorem change_sum (hp : p ∈ K) (ω : Menu T.support) :
    ∑ i ∈ ω.val, change hK p ω i = 0 := by
  simp only [change,Pi.sub_apply,Finset.sum_sub_distrib,policy_sum,history_sum hK hp,sub_self]

theorem history_total (hp : p ∈ K) (i : S) :
    total T (history hK p) i = p.2 i := by
  apply sub_eq_zero.mp
  refine residual_zero hK (e := fun z => total T (history hK z) i - z.2 i)
    ((continuousOn_finsetSum _ fun ω _ => continuousOn_const.mul
      (history_cont hK ω i)).sub ((continuous_apply i).comp continuous_snd).continuousOn) ?_ hp
  intro z hz t
  have d := (jointTrajectory_deriv_coords (hK.orbit_spec hz).2.2.2 (mem_univ t) i).2.hasDerivAt
    univ_mem
  apply ((HasDerivAt.fun_sum (u := menusFor T.support i) fun ω _ =>
    (history_rate hK ω i z hz t).const_mul (T.parameters.mass ω)).sub d).congr_deriv
  rw [← total_policy]
  simp only [total,change,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  ring

include hK in
theorem excess_identity (hb : Benchmark T b) (hp : p ∈ K) (i : S) :
    p.2 i * (p.1 i - b i) = premium T b i := by
  apply sub_eq_zero.mp
  refine residual_zero hK (e := fun z => z.2 i * (z.1 i - b i) - premium T b i)
    (by fun_prop) ?_ hp
  intro z hz t
  obtain ⟨hv,hx⟩ := jointTrajectory_deriv_coords (hK.orbit_spec hz).2.2.2 (mem_univ t) i
  apply (((hx.hasDerivAt univ_mem).mul ((hv.hasDerivAt univ_mem).sub_const (b i))).sub_const
    (premium T b i)).congr_deriv
  dsimp only
  rw [assessment_identity T β _ hb]
  field_simp [((hK.domain ((hK.orbit_spec hz).2.1 t)).2.1 i).ne',
    (propensity_pos T β (hK.orbit z t).1 i).ne']
  ring

theorem marginal_history (hb : Benchmark T b) (hp : p ∈ K) (i : S) :
    marginal T b (history hK p) i = p.1 i := by
  rw [marginal,history_total hK hp,← excess_identity hK hb hp i,
    mul_div_cancel_left₀ _ ((hK.domain hp).2.1 i).ne',add_sub_cancel]

end CQL.Competitive
