module

public import CQL.BlockDeterminants.Support
public import CQL.BlockDeterminants.Derivative

/-!
# Normalizing the masses of a connected component

There is no lower bound on any block's total probability apart from
strict positivity. Every component, including one with no free entries,
determines a positive normalized menu distribution and a reduced tree.
-/

@[expose] public section
noncomputable section
namespace CQL.BlockDeterminants
open Critical Finset Matrix
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} {k : S}

def total (m : PositiveSimplex (Menu H)) (k : S) :=
  ∑ ω : Menu (localSupport H k), m.val (original ω)

theorem total_pos (m : PositiveSimplex (Menu H)) (k : S) : 0 < total m k := by
  obtain ⟨ω⟩ := (localSupport H k).nonempty_menu
  exact sum_pos (fun _ _ => m.property.1 _) ⟨ω,mem_univ _⟩

def normalized (m : PositiveSimplex (Menu H)) (k : S) : PositiveSimplex (Menu (localSupport H k)) :=
  ⟨fun ω => m.val (original ω) / total m k,
   fun _ => div_pos (m.property.1 _) (total_pos _ _),by
    rw [← sum_div]
    exact div_self (total_pos _ _).ne'⟩

/-- Only masses in the indicated component are constrained. -/
theorem normalized_scale {m n : PositiveSimplex (Menu H)} {c : ℝ} (hc : 0 < c)
    (h : ∀ ω : Menu (localSupport H k), n.val (original ω) = c * m.val (original ω)) :
    normalized n k = normalized m k := by
  apply Subtype.ext
  funext ω
  have ht : total n k = c * total m k := by simp only [total,h,mul_sum]
  change n.val (original ω) / total n k = m.val (original ω) / total m k
  rw [h,ht,mul_div_mul_left _ _ hc.ne']

def localPayoff (p : Parameters H) (k : S) (e : Incidence (localSupport H k)) :=
  p.payoff ⟨original e.1,⟨e.2.val.val,original_mem.mpr e.2.property⟩⟩

abbrev blockTree (T : ReducedTree S) (k : S) : ReducedTree (Vertex T.support k) :=
  ⟨localSupport T.support k,Folds.table (normalized (masses T) k) (localPayoff T.parameters k)⟩

theorem block_payoff (T : ReducedTree S) (k : S) (ω : Menu (localSupport T.support k))
    (i : Vertex T.support k) (hi : i ∈ ω.val) :
    payoff0 (blockTree T k) ω.val i = payoff0 T (original ω).val i.val := by
  rw [payoff0_of_mem (blockTree T k) ω.property hi,
    payoff0_of_mem T (original ω).property (original_mem.mpr hi)]
  rfl

theorem block_propensity (T : ReducedTree S) (k : S) (β : Sensitivity) (v : Valuation S)
    (i : Vertex T.support k) :
    propensity (blockTree T k) β (v ∘ Subtype.val) i =
      propensity T β v i.val / total (masses T) k := by
  unfold propensity selectionMass
  rw [entry_sum,entry_sum,← (entryEquiv i).sum_comp,sum_div]
  refine sum_congr rfl fun ω _ => ?_
  change T.parameters.mass (original ω.val) / total (masses T) k *
    logit β (v ∘ Subtype.val) ω.val.val i =
    T.parameters.mass (original ω.val) * logit β v (original ω.val).val i.val / total (masses T) k
  rw [local_logit β v ω.val i,div_mul_eq_mul_div]

theorem block_weight (T : ReducedTree S) (k : S) (β : Sensitivity) (v : Valuation S)
    (i : Vertex T.support k) (ω : Menu (localSupport T.support k)) :
    conditionalWeight (blockTree T k) β (v ∘ Subtype.val) i ω =
      conditionalWeight T β v i.val (original ω) := by
  simp only [conditionalWeight]
  rw [block_propensity,local_logit β v ω i]
  change T.parameters.mass (original ω) / total (masses T) k * _ / _ = _
  rw [div_mul_eq_mul_div,div_div_div_cancel_right₀ (total_pos _ _).ne']

theorem block_assessment (T : ReducedTree S) (k : S) (β : Sensitivity) (v : Valuation S) :
    assessment (blockTree T k) β (v ∘ Subtype.val) =
      assessment T β v ∘ Subtype.val := by
  funext i
  rw [Function.comp_apply,assessment_eq_weightedSum,assessment_eq_weightedSum,
    entry_sum,entry_sum,← (entryEquiv i).sum_comp]
  refine sum_congr rfl fun ω _ => ?_
  rw [block_weight T k β v i ω.val,block_payoff T k ω.val i ω.property]
  rfl

theorem rescale_assessment {p q : Parameters H} {c : ℝ} (hc : 0 < c)
    (h : ∀ ω : Menu (localSupport H k), q.mass (original ω) = c * p.mass (original ω))
    (hp : localPayoff q k = localPayoff p k)
    (β : Sensitivity) (v : Valuation S) (i : Vertex H k) :
    assessment ⟨H,q⟩ β v i.val = assessment ⟨H,p⟩ β v i.val := by
  have he : blockTree ⟨H,q⟩ k = blockTree ⟨H,p⟩ k := by
    unfold blockTree
    rw [normalized_scale (m := masses ⟨H,p⟩) (n := masses ⟨H,q⟩) hc h,hp]
  exact ((congrFun (block_assessment ⟨H,q⟩ k β v) i).symm.trans
    ((congrArg (fun T => assessment T β (v ∘ Subtype.val) i) he).trans
      (congrFun (block_assessment ⟨H,p⟩ k β v) i)))

theorem sve_blocks (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) :
    IsSVE T β v ↔ ∀ k, IsSVE (blockTree T k) β (v ∘ Subtype.val) := by
  constructor
  · intro hv k
    exact (congrArg (fun f => f ∘ Subtype.val) (show v = assessment T β v from hv)).trans
      (block_assessment T k β v).symm
  intro h
  funext i
  exact congrFun ((show v ∘ Subtype.val = _ from h i).trans (block_assessment T i β v))
    ⟨i,self_component _ _⟩

theorem block_jacobian (T : ReducedTree S) (k : S) (β : Sensitivity) (v : Valuation S) :
    jacobian (blockTree T k) β (v ∘ Subtype.val) =
      (jacobian T β v).toSquareBlockProp fun i => i ∈ component T.support k := by
  ext i j
  simp only [toSquareBlockProp,toBlock_apply,jacobian,LinearMap.toMatrix'_apply,
    ContinuousLinearMap.coe_coe,assessment_partial_eq_centered]
  rw [entry_sum,entry_sum,← (entryEquiv i).sum_comp]
  congr 1
  refine sum_congr rfl fun ω _ => ?_
  rw [block_weight T k β v i ω.val,block_payoff T k ω.val i ω.property,local_logit β v ω.val j,block_assessment]
  rfl

theorem off_block (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)
    {i j : S} (h : ¬Linked T.support i j) : jacobian T β v i j = 0 := by
  rw [jacobian,LinearMap.toMatrix'_apply,ContinuousLinearMap.coe_coe,assessment_partial_eq_centered]
  have hz (ω : Menu T.support) (hω : ω ∈ menusFor T.support i) : j ∉ ω.val :=
    fun hj => h (linked ⟨ω,mem_menusFor.mp hω,hj⟩)
  rw [sum_eq_zero (fun ω hω => by rw [logit_of_notMem _ _ (hz ω hω),mul_zero,zero_mul]),
    mul_zero]

theorem residual_product (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) :
    Regularity.orientationDet T β v = ∏ c ∈ univ.image (label T.support),
      ((1 - jacobian T β v).toSquareBlock (label T.support) c).det := by
  rw [Regularity.orientationDet,← LinearMap.det_toMatrix',map_sub,LinearMap.toMatrix'_one]
  apply block_product
  intro i j h
  have hn : i ≠ j := by rintro rfl; exact h .refl
  change (1 - jacobian T β v) i j = _
  simp [hn,off_block T β v h]

end CQL.BlockDeterminants
