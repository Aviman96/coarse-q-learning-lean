module

public import CQL.DistinctFolds.Cofactors
public import CQL.DistinctFolds.Gradient

/-!
# Recovering the valuation from the payoff gradient

December 24, lines 3099–3105. The row sum of the gradient recovers the
normalized left vector. In an inactive row the one available weight
is one, whether or not its left entry vanishes. All comparisons use
the same support, masses and payoff table.
-/

@[expose] public section
noncomputable section
namespace CQL.DistinctFolds
open Folds Critical BlockDeterminants Filter Regularity
open scoped Matrix Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Coordinates H E} {q : E} {p : Parameters H}
    {β : Sensitivity} {v w ℓ : Valuation S} {f g : E → Plane S}

theorem weight_one {T : ReducedTree S} {i : S}
    (hi : ¬ Active T.support i) (ω : Entry T.support i) :
    conditionalWeight T β v i ω.val = 1 := by
  have he := sum_conditionalWeight T β v i
  rw [entry_sum,Fintype.sum_eq_single ω] at he
  · exact he
  intro τ hτ
  exact (hτ (Subtype.ext (single_menu hi τ.property ω.property))).elim

def rowSum (G : Incidence H → ℝ) (i : S) :=
  ∑ ω : Entry H i, G (incidenceEquiv H ⟨i,ω⟩)

theorem Branch.row_sum (h : Branch Q q (v,(β:ℝ)) f) (hq : Q.read q = data p)
    (hl : LeftNull ⟨H,p⟩ β v ℓ) (hn : ℓ ≠ 0) (i : S) :
    rowSum (payoffGradient Q f q) i = ℓ i / (ℓ ⬝ᵥ column ⟨H,p⟩ β v) := by
  have he := sum_conditionalWeight ⟨H,p⟩ β v i
  rw [entry_sum] at he
  unfold rowSum
  simp_rw [h.gradient hq hl hn]
  change (∑ ω : Entry H i, ℓ i * conditionalWeight ⟨H,p⟩ β v i ω.val /
    (ℓ ⬝ᵥ column ⟨H,p⟩ β v)) = _
  rw [← Finset.sum_div,← Finset.mul_sum,he,mul_one]

theorem Branch.recover_row (h : Branch Q q (v,(β:ℝ)) f) (hq : Q.read q = data p)
    (hs : ¬RegularAt ⟨H,p⟩ β v) (hc : Cofactors ⟨H,p⟩ β v)
    {i : S} (hi : Active H i) (ω : Entry H i) :
    conditionalWeight ⟨H,p⟩ β v i ω.val =
      payoffGradient Q f q (incidenceEquiv H ⟨i,ω⟩) / rowSum (payoffGradient Q f q) i := by
  have hj : DistinctFolds.simple ⟨H,p⟩ β v := by
    have he := h.simple.self_of_nhds.2
    rw [atChart_eq Q hq,h.center] at he
    exact he
  obtain ⟨l,hl,hn⟩ := hc.left_exists hs
  rw [h.row_sum hq hl hn,h.gradient hq hl hn,
    div_div_div_cancel_right₀ (hl.nonzero hj hn)]
  exact (mul_div_cancel_left₀ _ (hc.active_ne hj hs hl hn i hi)).symm

theorem Branch.identify (h : Branch Q q (v,(β:ℝ)) f) (k : Branch Q q (w,(β:ℝ)) g)
    (hq : Q.read q = data p)
    (hv : IsSVE ⟨H,p⟩ β v) (hs : ¬RegularAt ⟨H,p⟩ β v) (hc : Cofactors ⟨H,p⟩ β v)
    (hw : IsSVE ⟨H,p⟩ β w) (ht : ¬RegularAt ⟨H,p⟩ β w) (hd : Cofactors ⟨H,p⟩ β w)
    (he : payoffGradient Q f q = payoffGradient Q g q) : v = w := by
  refine Eq.trans (show v = assessment ⟨H,p⟩ β v from hv)
    (Eq.trans ?_ (show w = assessment ⟨H,p⟩ β w from hw).symm)
  funext i
  rw [assessment_eq_weightedSum,assessment_eq_weightedSum,entry_sum,entry_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  congr 1
  by_cases hi : Active H i
  · rw [h.recover_row hq hs hc hi ω,k.recover_row hq ht hd hi ω,he]
  rw [weight_one (T := ⟨H,p⟩) hi ω,weight_one (T := ⟨H,p⟩) hi ω]

theorem Branch.transverse (h : Branch Q q (v,(β:ℝ)) f) (k : Branch Q q (w,(β:ℝ)) g)
    (hq : Q.read q = data p)
    (hv : IsSVE ⟨H,p⟩ β v) (hs : ¬RegularAt ⟨H,p⟩ β v) (hc : Cofactors ⟨H,p⟩ β v)
    (hw : IsSVE ⟨H,p⟩ β w) (ht : ¬RegularAt ⟨H,p⟩ β w) (hd : Cofactors ⟨H,p⟩ β w)
    (hne : v ≠ w) :
    fderiv ℝ (height f - height g) q ≠ 0 := by
  have hf : AnalyticAt ℝ (height f) q := analyticAt_snd.comp h.analytic
  have hg : AnalyticAt ℝ (height g) q := analyticAt_snd.comp k.analytic
  rw [fderiv_sub hf.differentiableAt hg.differentiableAt,ne_eq,sub_eq_zero]
  intro he
  apply hne
  apply h.identify k hq hv hs hc hw ht hd
  funext e
  rw [payoffGradient,he,payoffGradient]

end CQL.DistinctFolds
