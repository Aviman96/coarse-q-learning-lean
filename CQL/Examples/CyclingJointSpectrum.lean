module

public import CQL.Examples.CyclingSpectrum
public import CQL.Dynamics.RelativeJointDynamics

/-! E.1's spectrum in the canonical valuation/frequency chart. The independent
calculation here uses the actual normalized derivative and the A.7 tangent
correspondence. Its dimensions agree with the historical-frequency/error chart. -/

@[expose] public section
noncomputable section
open Matrix Polynomial Module
namespace CQL.Cycling

def valuationJacobian (β : Sensitivity) : Valuation Classes →L[ℝ] Valuation Classes :=
  let e (i : Classes) := (ContinuousLinearMap.proj i : Valuation Classes →L[ℝ] ℝ)
  let k := (β:ℝ)/4
  ContinuousLinearMap.pi fun i => ![-e 0,k • (e 2-e 0)-e 1,k • (e 2-e 1)-e 2] i

theorem hasFDerivAt_normalized_center (β : Sensitivity) :
    HasFDerivAt (normalizedDrift baseTree β) (valuationJacobian β) 0 := by
  let e (i : Classes) := (ContinuousLinearMap.proj i : Valuation Classes →L[ℝ] ℝ)
  let k := (β:ℝ)/4
  let a (v : Valuation Classes) := (shares β v).1
  let c (v : Valuation Classes) := (shares β v).2
  have ha : HasFDerivAt a (k • (e 0-e 1)) 0 :=
    hasFDerivAt_tied_share β ((e 0).hasFDerivAt.sub (e 1).hasFDerivAt) (by simp)
  have hc : HasFDerivAt c (k • (e 2-e 1)) 0 :=
    hasFDerivAt_tied_share β ((e 2).hasFDerivAt.sub (e 1).hasFDerivAt) (by simp)
  have ha₀ : a 0 = 1/2 := by simp [a]
  have hc₀ : c 0 = 1/2 := by simp [c]
  have hb : HasFDerivAt (fun v => bValue (a v) (c v)) (k • (e 2-e 0)) 0 := by
    have H := hasFDerivAt_ratio_zero (hc.sub ha) (by simp [ha₀,hc₀])
      (w := fun v => 2-a v-c v) (((differentiableAt_const 2).sub ha.differentiableAt).sub hc.differentiableAt)
      (by norm_num [ha₀,hc₀])
    apply H.congr_fderiv
    apply ContinuousLinearMap.ext
    intro w
    norm_num [ha₀,hc₀]
    ring
  have hh : HasFDerivAt (fun v => cValue (3/2) (c v)) (k • (e 2-e 1)) 0 := by
    have H := hasFDerivAt_ratio_zero ((hc.sub_const (1/2)).const_mul (3/2:ℝ)) (by simp [hc₀])
      (w := fun v => 1+c v) ((differentiableAt_const 1).add hc.differentiableAt) (by norm_num [hc₀])
    apply H.congr_fderiv
    norm_num [hc₀,smul_smul]
    congr 1
    ring
  apply hasFDerivAt_pi.mpr
  intro i
  simp only [normalizedDrift,assessment_eq]
  fin_cases i
  · convert! ((e 0).hasFDerivAt (x := 0)).neg using 1
    funext w
    simp [recovered,e]
  · exact hb.sub (e 1).hasFDerivAt
  · exact hh.sub (e 2).hasFDerivAt

def valuationMatrix (β : Sensitivity) : Matrix Classes Classes ℝ :=
  let k := (β:ℝ)/4
  !![-1,0,0;-k,-1,k;0,-k,k-1]

theorem normalized_center_matrix (β : Sensitivity) :
    LinearMap.toMatrix' (normalizedJacobian baseTree β 0) = valuationMatrix β := by
  rw [← fderiv_normalizedDrift_eq_normalizedJacobian,(hasFDerivAt_normalized_center β).fderiv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix'_apply,valuationJacobian,valuationMatrix]

theorem normalized_center_charpoly (β : Sensitivity) :
    (normalizedJacobian baseTree β 0).charpoly = (planarJacobian β).toLinearMap.charpoly * (X+1) := by
  rw [← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℝ Classes)]
  change (LinearMap.toMatrix' (normalizedJacobian baseTree β 0)).charpoly = _
  rw [normalized_center_matrix,planar_charpoly,Matrix.charpoly,Matrix.det_fin_three]
  norm_num [valuationMatrix,Matrix.charmatrix_apply]
  rw [show (C (2:ℝ) : Polynomial ℝ) = 2 from map_ofNat _ _]
  ring

/-- This is the fderiv of the relative chart of the original joint (v,x) field. -/
theorem relative_joint_roots (β : Sensitivity) :
    complexCharacteristicRoots (fderiv ℝ (relativeJointDrift baseTree β (0,frequencies)) 0).toLinearMap =
      {positiveRoot β,negativeRoot β} + Multiset.replicate 3 (-1) := by
  rw [← propensity_zero (3/2) β,fderiv_relativeJointDrift baseTree β 0 (isSVE_zero _ _),jointTangentJacobian_complexRoots]
  have hx : (X+1 : Polynomial ℝ) ≠ 0 := by simpa using X_add_C_ne_zero (1:ℝ)
  have hr : (X+1 : Polynomial ℝ).aroots ℂ = {-1} := by
    rw [aroots_def,Polynomial.map_add,map_X,Polynomial.map_one,← C_1,roots_X_add_C]
  rw [complexCharacteristicRoots,normalized_center_charpoly,aroots_mul (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero hx),hr]
  rw [← complexCharacteristicRoots,planar_roots]
  change ({positiveRoot β,negativeRoot β} + {-1}) + Multiset.replicate 2 (-1:ℂ) = _
  rw [add_assoc]
  rfl

theorem sufficient_joint_roots (β : Sensitivity) :
    complexCharacteristicRoots (fderiv ℝ (fun u => chartVelocity (sufficientDrift baseTree β (chartState u)))
      chartCenter).toLinearMap = {positiveRoot β,negativeRoot β} + Multiset.replicate 3 (-1) := by
  rw [(hasFDerivAt_chart_actualDrift β).fderiv,chart_roots]

theorem actual_planar_roots (β : Sensitivity) :
    complexCharacteristicRoots (fderiv ℝ (planarDrift β) center).toLinearMap = {positiveRoot β,negativeRoot β} := by
  rw [(hasFDerivAt_planarDrift β).fderiv,planar_roots]

theorem root_real_parts (β : Sensitivity) :
    (positiveRoot β).re = (β:ℝ)/8-1 ∧ (negativeRoot β).re = (β:ℝ)/8-1 := ⟨rfl,rfl⟩

theorem above_eight (β : Sensitivity) (hβ : 8 < (β:ℝ)) :
    (∀ z ∈ complexCharacteristicRoots (fderiv ℝ (planarDrift β) center).toLinearMap, 0 < z.re) ∧
    let roots := complexCharacteristicRoots (fderiv ℝ (relativeJointDrift baseTree β (0,frequencies)) 0).toLinearMap
    HyperbolicSpectrum roots ∧ unstableRootCount roots = 2 ∧
      roots.filter (fun z => z.re < 0) = Multiset.replicate 3 (-1) := by
  have hp : 0 < (positiveRoot β).re := by change 0 < (β:ℝ)/8-1; linarith
  have hn : 0 < (negativeRoot β).re := hp
  rw [actual_planar_roots,relative_joint_roots]
  constructor
  · intro z hz
    simp only [Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · refine ⟨?_,?_,?_⟩
    · intro z hz
      simp only [Multiset.mem_add,Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton] at hz
      rcases hz with (rfl | rfl) | hn'
      · exact hp.ne'
      · exact hn.ne'
      · rw [Multiset.eq_of_mem_replicate hn']; norm_num
    · norm_num [unstableRootCount,Multiset.filter_add,Multiset.insert_eq_cons,hp,hn,Multiset.replicate_succ]
    · norm_num [Multiset.filter_add,Multiset.insert_eq_cons,hp.not_gt,hn.not_gt,Multiset.replicate_succ]

theorem below_eight (β : Sensitivity) (hβ : (β:ℝ) < 8) :
    ∀ z ∈ complexCharacteristicRoots (fderiv ℝ (relativeJointDrift baseTree β (0,frequencies)) 0).toLinearMap, z.re < 0 := by
  rw [relative_joint_roots]
  intro z hz
  simp only [Multiset.mem_add,Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton] at hz
  rcases hz with (rfl | rfl) | h
  · change (β:ℝ)/8-1 < 0; linarith
  · change (β:ℝ)/8-1 < 0; linarith
  · rw [Multiset.eq_of_mem_replicate h]; norm_num

theorem critical_roots (β : Sensitivity) (hβ : (β:ℝ)=8) :
    positiveRoot β = ⟨0,Real.sqrt 3⟩ ∧ negativeRoot β = ⟨0,-Real.sqrt 3⟩ := by
  constructor <;> apply Complex.ext <;> simp [positiveRoot,negativeRoot,hβ]

/-- Parameterization of the three stable eigendirections of the full chart.
The tilted frequency component accounts for the off-plane coupling. -/
def stableEmbedding : Valuation Classes →L[ℝ] JointChart :=
  let e (i : Classes) := (ContinuousLinearMap.proj i : Valuation Classes →L[ℝ] ℝ)
  (((3:ℝ) • e 1 - (2:ℝ) • e 2).prod ((6:ℝ) • e 0 - (2:ℝ) • e 2)).prod (ContinuousLinearMap.id ℝ _)

theorem chartJacobian_stableEmbedding (β : Sensitivity) (e : Valuation Classes) :
    chartJacobian β (stableEmbedding e) = -stableEmbedding e := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl <;>
    simp [chartJacobian_apply,planarJacobian_apply,transverseCoupling,stableEmbedding] <;> ring

theorem stableEmbedding_dimension :
    Module.finrank ℝ (LinearMap.range stableEmbedding.toLinearMap) = 3 := by
  rw [LinearMap.finrank_range_of_inj (f := stableEmbedding.toLinearMap) (fun u v he => congrArg Prod.snd he)]
  simp [Valuation,Classes,Module.finrank_fintype_fun_eq_card]

theorem critical_not_hyperbolic (β : Sensitivity) (hβ : (β:ℝ)=8) :
    ¬HyperbolicSpectrum (complexCharacteristicRoots (fderiv ℝ (relativeJointDrift baseTree β (0,frequencies)) 0).toLinearMap) := by
  rw [relative_joint_roots]
  intro h
  have hz := h (positiveRoot β) (Multiset.mem_add.mpr (Or.inl (by simp [Multiset.insert_eq_cons])))
  exact hz (by change (β:ℝ)/8-1=0; rw [hβ]; norm_num)

end CQL.Cycling
