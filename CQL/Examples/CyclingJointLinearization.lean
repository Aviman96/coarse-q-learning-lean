module

public import CQL.Examples.CyclingLinearization

/-! The two historical frequencies and three reward discrepancies give an
invertible affine chart of the actual total-frequency-one hyperplane. This
chart keeps all five directions of the joint harmonic-visit field. -/

@[expose] public section
noncomputable section
open Set
namespace CQL.Cycling

abbrev JointChart := (ℝ × ℝ) × Valuation Classes

def chartCoordinates (z : State) : JointChart := (project z,errors z)

def chartState (u : JointChart) : State :=
  ((planePoint u.1).1, (planePoint u.1).2 + u.2)

def chartVelocity (dz : State) : JointChart := (projectLinear dz,errorsLinear dz)

def chartDrift (β : Sensitivity) (u : JointChart) : JointChart :=
  (shares β ((chartState u).2 / (chartState u).1) - u.1, -u.2)

def chartCenter : JointChart := (center,0)

theorem chartCoordinates_chartState (u : JointChart) : chartCoordinates (chartState u) = u := by
  apply Prod.ext (project_planePoint _)
  funext i
  fin_cases i <;> dsimp [chartCoordinates,chartState,errors,planePoint] <;> ring

theorem chartState_chartCoordinates {z : State} (h : ∑ i, z.1 i = 1) : chartState (chartCoordinates z) = z := by
  have he := sub_planePoint_project h
  have full := (sub_eq_iff_eq_add).mp he
  apply Prod.ext
  · simpa [chartState,chartCoordinates] using (congrArg Prod.fst full).symm
  · simpa [chartState,chartCoordinates,add_comm] using (congrArg Prod.snd full).symm

theorem chartState_admissible (u : JointChart) :
    chartState u ∈ sufficientStateDomain Classes ↔ u.1 ∈ chartDomain := by
  constructor
  · intro h; exact (planePoint_admissible_iff (p := u.1)).mp ⟨h.1,mem_univ _⟩
  · intro h; exact ⟨((planePoint_admissible_iff (p := u.1)).mpr h).1,mem_univ _⟩

theorem jointChart_bijOn :
    BijOn chartState {u : JointChart | u.1 ∈ chartDomain} (sufficientStateDomain Classes) := by
  refine ⟨fun u => (chartState_admissible u).2,fun u _ v _ h => ?_,fun z hz => ?_⟩
  · simpa only [chartCoordinates_chartState] using congrArg chartCoordinates h
  · exact ⟨chartCoordinates z,project_mem_chartDomain hz,chartState_chartCoordinates hz.1.2⟩

/-- The linear coordinate map sends the actual vector field to the chart field,
including at off-plane states. -/
theorem chart_actualDrift (β : Sensitivity) (u : JointChart) (h : u.1 ∈ chartDomain) :
    chartVelocity (sufficientDrift baseTree β (chartState u)) = chartDrift β u := by
  have hz := (chartState_admissible u).2 h
  have he := congrArg Prod.snd (chartCoordinates_chartState u)
  have hp := congrArg Prod.fst (chartCoordinates_chartState u)
  exact Prod.ext ((projectLinear_sufficientDrift β hz).trans (congrArg (_ - ·) hp))
    ((errorsLinear_sufficientDrift β hz).trans (congrArg Neg.neg he))

theorem chartState_center : chartState chartCenter = (frequencies,0) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> norm_num [chartState,chartCenter,center,planePoint,frequencies]

theorem chartCenter_admissible : chartCenter.1 ∈ chartDomain := by norm_num [chartCenter,center,chartDomain]

abbrev planeProj := ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Valuation Classes)
abbrev errorProj := ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Valuation Classes)

def transverseCoupling (β : Sensitivity) : Valuation Classes →L[ℝ] (ℝ × ℝ) :=
  let e (i : Classes) := (ContinuousLinearMap.proj i : Valuation Classes →L[ℝ] ℝ)
  ((((β:ℝ)/4) • (6 • e 0 - 3 • e 1)).prod (((β:ℝ)/4) • (2 • e 2 - 3 • e 1)))

/-- The upper off-diagonal block measures how valuation errors move the menu
shares. The lower block is exactly minus the identity on the three discrepancies. -/
def chartJacobian (β : Sensitivity) : JointChart →L[ℝ] JointChart :=
  ((planarJacobian β).coprod (transverseCoupling β)).prod (-errorProj)

theorem chartJacobian_apply (β : Sensitivity) (h : JointChart) :
    chartJacobian β h = (planarJacobian β h.1 + transverseCoupling β h.2, -h.2) := rfl

theorem hasFDerivAt_chartDrift (β : Sensitivity) :
    HasFDerivAt (chartDrift β) (chartJacobian β) chartCenter := by
  let Q := qProj.comp planeProj
  let R := rProj.comp planeProj
  let E (i : Classes) := (ContinuousLinearMap.proj i : Valuation Classes →L[ℝ] ℝ).comp errorProj
  let v (i : Classes) (u : JointChart) := (chartState u).2 i / (chartState u).1 i
  have hv (i : Classes) : v i chartCenter = 0 := by simp [v,chartState_center]
  have xdiff (i : Classes) : DifferentiableAt ℝ (fun u : JointChart => (chartState u).1 i) chartCenter := by
    fin_cases i <;> dsimp [chartState,planePoint] <;> fun_prop
  have ha : HasFDerivAt (v 0) ((6:ℝ) • E 0) chartCenter := by
    rw [show v 0 = fun u => E 0 u / (chartState u).1 0 from funext fun u => by simp [v,chartState,planePoint,E,Matrix.vecHead]]
    apply (hasFDerivAt_ratio_zero ((E 0).hasFDerivAt (x := chartCenter))
      (show E 0 chartCenter = 0 from rfl) (xdiff 0) (by norm_num [chartState_center,frequencies])).congr_fderiv
    norm_num [chartState_center,frequencies]
  have hB : HasFDerivAt (v 1) (R-Q+(3:ℝ) • E 1) chartCenter := by
    have hu := (((R.hasFDerivAt (x := chartCenter)).sub Q.hasFDerivAt).const_mul (1/3:ℝ)).add (E 1).hasFDerivAt
    have eqn : (fun u : JointChart => (chartState u).2 1) = fun u => (1/3:ℝ)*(R u-Q u)+E 1 u := by
      funext u; dsimp [chartState,planePoint,Q,R,E]; ring
    rw [show v 1 = fun u => (chartState u).2 1 / (chartState u).1 1 from rfl]
    simp_rw [fun u => congrFun eqn u]
    apply (hasFDerivAt_ratio_zero hu (by norm_num [Q,R,E,chartCenter,center]) (xdiff 1)
      (by norm_num [chartState_center,frequencies])).congr_fderiv
    apply ContinuousLinearMap.ext
    intro w
    norm_num [chartState_center,frequencies]
    ring
  have hC : HasFDerivAt (v 2) (R+(2:ℝ) • E 2) chartCenter := by
    have hu := (((R.hasFDerivAt (x := chartCenter)).sub_const (1/2)).const_mul (1/2:ℝ)).add (E 2).hasFDerivAt
    have eqn : (fun u : JointChart => (chartState u).2 2) = fun u => (1/2:ℝ)*(R u-1/2)+E 2 u := by
      funext u; dsimp [chartState,planePoint,R,E]; ring
    rw [show v 2 = fun u => (chartState u).2 2 / (chartState u).1 2 from rfl]
    simp_rw [fun u => congrFun eqn u]
    apply (hasFDerivAt_ratio_zero hu (by norm_num [R,E,chartCenter,center]) (xdiff 2)
      (by norm_num [chartState_center,frequencies])).congr_fderiv
    apply ContinuousLinearMap.ext
    intro w
    norm_num [chartState_center,frequencies]
    ring
  have dA := (hasFDerivAt_tied_share β (ha.sub hB) (by simp [hv])).sub Q.hasFDerivAt
  have dC := (hasFDerivAt_tied_share β (hC.sub hB) (by simp [hv])).sub R.hasFDerivAt
  apply (((dA.prodMk dC).prodMk errorProj.hasFDerivAt.neg)).congr_fderiv
  apply ContinuousLinearMap.ext
  intro w
  refine Prod.ext (Prod.ext ?_ ?_) rfl <;>
    simp [Q,R,E,chartJacobian,planarJacobian,transverseCoupling,ContinuousLinearMap.coprod_apply] <;> ring

/-- The velocity chart is exactly the derivative of the affine coordinate map.
This identity also applies to off-plane trajectories. -/
theorem chartCoordinates_line (z dz : State) (t : ℝ) :
    chartCoordinates (z+t • dz) = chartCoordinates z + t • chartVelocity dz := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · dsimp [chartCoordinates,chartVelocity,project,projectLinear]; ring
  · dsimp [chartCoordinates,chartVelocity,project,projectLinear]; ring
  · funext i; fin_cases i <;> dsimp [chartCoordinates,chartVelocity,errors,errorsLinear] <;> ring

theorem hasDerivAt_chartCoordinates_line (z dz : State) :
    HasDerivAt (fun t : ℝ => chartCoordinates (z+t • dz)) (chartVelocity dz) 0 := by
  simp_rw [chartCoordinates_line]
  simpa using (hasDerivAt_id (0:ℝ)).smul_const (chartVelocity dz) |>.const_add (chartCoordinates z)

theorem isOpen_chartDomain : IsOpen chartDomain :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))

theorem hasFDerivAt_chart_actualDrift (β : Sensitivity) :
    HasFDerivAt (fun u => chartVelocity (sufficientDrift baseTree β (chartState u)))
      (chartJacobian β) chartCenter := by
  apply (hasFDerivAt_chartDrift β).congr_of_eventuallyEq
  filter_upwards [(isOpen_chartDomain.preimage (continuous_fst (Y := Valuation Classes))).mem_nhds chartCenter_admissible] with u hu
  exact chart_actualDrift β u hu

end CQL.Cycling
