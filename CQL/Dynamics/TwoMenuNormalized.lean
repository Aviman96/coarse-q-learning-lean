module

public import CQL.Dynamics.NormalizedChainSets
public import CQL.Dynamics.TwoMenuReduction
import Mathlib.Tactic.Ring

/-! December 24, Appendix C.6, lines 4020–4025, physical p. 77.
On a normalized chain set the affine residuals solve e' = -e. Both
extrema are zero, so one scalar gives the shared valuation coordinates. -/

@[expose] public section
noncomputable section
open Set

namespace CQL.IsNormalizedChainSet

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {T : ReducedTree S} {β : Sensitivity} {K : Set (Valuation S)}
variable {p q : Valuation S}

private theorem residual_eq_zero (hK : IsNormalizedChainSet T β K)
    {e : Valuation S → ℝ} (he : Continuous e)
    (hd : ∀ v ∈ K, ∀ t ≥ 0, HasDerivWithinAt (fun s => e (normalizedFlow T β s v))
      (-e (normalizedFlow T β t v)) (Ici 0) t) (hp : p ∈ K) : e p = 0 := by
  obtain ⟨x, hx, hmin⟩ := hK.compact.exists_isMinOn hK.nonempty he.continuousOn
  obtain ⟨y, hy, hmax⟩ := hK.compact.exists_isMaxOn hK.nonempty he.continuousOn
  have at_extreme (z) (hz : z ∈ K) (h : IsExtrOn e K z) : e z = 0 :=
    neg_eq_zero.mp (hK.derivative_zero_at_extremum (du := fun v => -e v) hd hz h)
  exact le_antisymm ((hmax hp).trans_eq (at_extreme y hy hmax.isExtrOn))
    ((at_extreme x hx hmin.isExtrOn).symm.trans_le (hmin hp))

/-- Every shared coordinate with nonzero payoff difference can be used
to recover the scalar. No division by a vanishing difference is needed. -/
private theorem shared_eq (hK : IsNormalizedChainSet T β K)
    (D : TwoMenuForm T β K) {i : S} (hi : i ∈ D.I) (hb : D.b i ≠ 0)
    (hp : p ∈ K) (hq : q ∈ K) : p i = q i := by
  let u := fun v : Valuation S => (v i - D.a i) / D.b i
  let du := fun v => normalizedDrift T β v i / D.b i
  have hu : Continuous u := ((continuous_apply i).sub continuous_const).div_const _
  have hdu : Continuous du :=
    ((continuous_apply i).comp (contDiff_normalizedDrift T β).continuous).div_const _
  have hd (v : Valuation S) (_ : v ∈ K) (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun s => u (normalizedFlow T β s v))
        (du (normalizedFlow T β t v)) (Ici 0) t :=
    ((hasDerivWithinAt_pi.mp (normalizedFlow_trajectory T β v t ht) i).sub_const _).div_const _
  have du_eq (v) (hv : v ∈ K) : du v = D.Q (∑ j ∈ D.I, Real.exp ((β:ℝ)*v j)) - u v := by
    change (assessment T β v i - v i) / D.b i = _
    rw [div_eq_iff hb, D.targets v hv i hi, show v i = D.a i + D.b i * u v by
      simp only [u, mul_div_cancel₀ _ hb, add_sub_cancel]]
    ring
  have line (v) (hv : v ∈ K) (j : S) (hj : j ∈ D.I) : v j = D.a j + D.b j * u v := by
    let e := fun w : Valuation S => w j - D.a j - D.b j * u w
    have he : Continuous e :=
      ((continuous_apply j).sub continuous_const).sub (continuous_const.mul hu)
    have de (w) (hw : w ∈ K) : -e w = normalizedDrift T β w j - D.b j * du w := by
      change -(w j - D.a j - D.b j * u w) = assessment T β w j - w j - D.b j * du w
      rw [du_eq w hw, D.targets w hw j hj]
      ring
    have hz : e v = 0 := by
      refine hK.residual_eq_zero he ?_ hv
      intro w hw t ht
      rw [de _ (hK.flow_mem hw ht)]
      exact ((hasDerivWithinAt_pi.mp (normalizedFlow_trajectory T β w t ht) j).sub_const
        (D.a j)).sub ((hd w hw t ht).const_mul (D.b j))
    exact (sub_eq_iff_eq_add'.mp (sub_eq_zero.mp hz))
  have along (v) (hv : v ∈ K) {c : ℝ} (he : u v = c) :
      du v = D.Q (∑ j ∈ D.I, Real.exp ((β:ℝ)*(D.a j + D.b j*c))) - c := by
    rw [du_eq v hv, ← he]
    congr 2
    exact Finset.sum_congr rfl fun j hj => by rw [line v hv j hj]
  have unique : u p = u q := by
    refine hK.scalar_eq_of_contact hu.continuousOn hdu.continuousOn hd D.dense ?_ hp hq
    intro c hne
    rcases lt_or_gt_of_ne hne with hn | hpos
    · exact Or.inl fun v hv he => (along v hv he).trans_lt (sub_neg.mpr hn)
    · exact Or.inr fun v hv he => (sub_pos.mpr hpos).trans_eq (along v hv he).symm
  rw [line p hp i hi, line q hq i hi, unique]

/-- Every normalized chain set with at most two supported menus is a
singleton SVE, including the case of zero sensitivity. -/
theorem eq_singleton_of_twoMenus (hK : IsNormalizedChainSet T β K)
    (h : T.support.menus.card ≤ 2) : ∃ v, IsSVE T β v ∧ K = {v} := by
  apply hK.eq_singleton_of_subsingleton
  intro p hp q hq
  funext i
  have fixed (hc : ∃ d : ℝ, ∀ v ∈ K, assessment T β v i = d) : p i = q i := by
    obtain ⟨d,hd⟩ := hc
    exact (hK.valuation_eq_of_constant_assessment hd hp).trans
      (hK.valuation_eq_of_constant_assessment hd hq).symm
  rcases twoMenuForm_or_constant T β K h
      (fun _ _ hc _ hv => hK.valuation_eq_of_constant_assessment (fun v _ => hc v) hv)
      with hc | hD
  · exact fixed (hc i)
  obtain ⟨D⟩ := hD
  by_cases hi : i ∈ D.I
  · by_cases hb : D.b i = 0
    · exact fixed ⟨D.a i, fun v hv => by rw [D.targets v hv i hi, hb, zero_mul, add_zero]⟩
    · exact hK.shared_eq D hi hb hp hq
  · exact fixed (D.outside i hi)

end CQL.IsNormalizedChainSet
