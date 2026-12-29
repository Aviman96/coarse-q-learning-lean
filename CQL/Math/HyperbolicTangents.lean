module

public import CQL.Math.CharacteristicFactors
public import CQL.Math.ComplexMaximum

/-!
# Compact sets with approximately linear two-sided tangents

This is a local estimate. At every point we need only one curve in the
set with the specified tangent at that point. The proof takes a maximum
for one complex observable at a time.
-/

@[expose] public section
noncomputable section
namespace CQL.Isolation
open Polynomial Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def HasTangents (A : Module.End ℝ E) (K : Set E) (ε : ℝ) : Prop :=
  ∀ x ∈ K, ∃ (w : ℝ → E) (e : E), w 0 = x ∧ (∀ᶠ t in 𝓝 0, w t ∈ K) ∧
    ‖e‖ ≤ ε ∧ HasDerivAt w (A x + e) 0

variable [FiniteDimensional ℝ E] {A : Module.End ℝ E} {K : Set E} {ε : ℝ}

theorem observation_bound (hc : IsCompact K) (h : HasTangents A K ε) (L : Obs E)
    (z : ℂ) {M : ℝ} (hb : ∀ x ∈ K, ‖(pull A L - z • L) x‖ ≤ M)
    {x : E} (hx : x ∈ K) : |z.re| * ‖L x‖ ≤ M + ‖L‖ * ε := by
  obtain ⟨p,hp,hmax⟩ := hc.exists_isMaxOn ⟨x,hx⟩ L.continuous.norm.continuousOn
  obtain ⟨w,e,hw,hm,he,hd⟩ := h p hp
  have hm' : IsLocalMax (fun t => ‖L (w t)‖ ^ 2) 0 := by
    filter_upwards [hm] with t ht
    rw [hw]
    exact pow_le_pow_left₀ (norm_nonneg _) (hmax ht) _
  have hs := scalar_estimate (z := z) (L.hasFDerivAt.comp_hasDerivAt 0 hd) hm'
  change |z.re| * ‖L (w 0)‖ ≤ ‖L (A p + e) - z * L (w 0)‖ at hs
  rw [hw,map_add,add_sub_right_comm] at hs
  exact (mul_le_mul_of_nonneg_left (hmax hx) (abs_nonneg z.re)).trans
    (hs.trans ((norm_add_le _ _).trans (add_le_add (hb p hp)
      ((L.le_opNorm e).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))))))

theorem factor_norm (A : Module.End ℝ E) (z : ℂ) (L : Obs E) :
    ‖pull A L - z • L‖ ≤ (‖LinearMap.toContinuousLinearMap A‖ + ‖z‖) * ‖L‖ := by
  apply (norm_sub_le _ _).trans
  rw [norm_smul,add_mul,mul_comm ‖LinearMap.toContinuousLinearMap A‖ ‖L‖]
  exact add_le_add (L.opNorm_comp_le (LinearMap.toContinuousLinearMap A)) le_rfl

theorem factor_estimate (A : Module.End ℝ E) (r : Multiset ℂ)
    (hr : ∀ z ∈ r, z.re ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {K : Set E} {ε : ℝ}, IsCompact K → HasTangents A K ε → 0 ≤ ε →
      ∀ L : Obs E, aeval (pull A) (factors r) L = 0 →
        ∀ x ∈ K, ‖L x‖ ≤ B * ‖L‖ * ε := by
  induction r using Multiset.induction_on with
  | empty =>
    refine ⟨0,le_rfl,?_⟩
    intro K ε _ _ _ L hL x _
    have hz : L = 0 := by simpa [factors] using hL
    simp [hz]
  | cons z r ih =>
    have hz := abs_pos.mpr (hr z (Multiset.mem_cons_self _ _))
    obtain ⟨B,hB,h⟩ := ih (fun w hw => hr w (Multiset.mem_cons_of_mem hw))
    let M := ‖LinearMap.toContinuousLinearMap A‖ + ‖z‖
    have hm : 0 ≤ M := add_nonneg (norm_nonneg _) (norm_nonneg _)
    refine ⟨(B * M + 1) / |z.re|,by positivity,?_⟩
    intro K ε hc ht he L hL x hx
    have hu := observation_bound hc ht L z
      (h hc ht he _ (remove_factor A L z r hL)) hx
    apply le_of_mul_le_mul_left _ hz
    refine hu.trans ?_
    have hf : ‖pull A L - z • L‖ ≤ M * ‖L‖ := factor_norm A z L
    calc
      _ ≤ B * (M * ‖L‖) * ε + ‖L‖ * ε := by gcongr
      _ = _ := by field_simp

end CQL.Isolation
