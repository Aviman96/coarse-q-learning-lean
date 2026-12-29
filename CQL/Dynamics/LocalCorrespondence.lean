module

public import CQL.Dynamics.SmoothFields
public import CQL.Equilibrium.Derivatives

/-!
# The intrinsic joint Jacobian at a common equilibrium

Proposition A.7, appendix lines 408–432 (PDF pp. 51–52), and the normalized
system at article lines 446–452 (PDF pp. 12–13). The affine chart translates
zero-sum frequency perturbations. The joint Jacobian at a stationary point
restricts to that tangent, with valuation diagonal block `Dg−I`, lower-left
block `DΛ`, and frequency diagonal block `−I`.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace CQL

variable {S : Type*} [Fintype S]

/-- The canonical inclusion of admissible perturbations in the ambient space. -/
def jointTangentInclusion (h : Valuation S × frequencyTangent S) : Valuation S × Valuation S :=
  (h.1, h.2.val)

theorem isometry_jointTangentInclusion : Isometry (@jointTangentInclusion S _) :=
  (isometry_id : Isometry (@id (Valuation S))).prodMap (fun _ _ => rfl)

/-- The affine coordinates centered at the reference state. -/
def jointTangentChart (q : Valuation S × Valuation S) (h : Valuation S × frequencyTangent S) :
    Valuation S × Valuation S := q + jointTangentInclusion h

def jointTangentChartDomain (q : Valuation S × Valuation S) :
    Set (Valuation S × frequencyTangent S) := {h | ∀ s, 0 < q.2 s + h.2.val s}

theorem isometry_jointTangentChart (q : Valuation S × Valuation S) :
    Isometry (jointTangentChart q) :=
  Isometry.of_dist_eq fun h k => by
    rw [jointTangentChart, jointTangentChart, dist_add_left]
    exact isometry_jointTangentInclusion.dist_eq h k

theorem isOpen_jointTangentChartDomain (q : Valuation S × Valuation S) :
    IsOpen (jointTangentChartDomain q) := by
  have h : Continuous (fun z : Valuation S × frequencyTangent S => q.2 + z.2.val) :=
    continuous_const.add (continuous_subtype_val.comp continuous_snd)
  have he : jointTangentChartDomain q = (fun z : Valuation S × frequencyTangent S => q.2 + z.2.val) ⁻¹'
      positiveFrequencyDomain S := by ext; simp [jointTangentChartDomain]
  rw [he]
  exact (isOpen_positiveFrequencyDomain S).preimage h

theorem zero_mem_jointTangentChartDomain {q : Valuation S × Valuation S}
    (hq : q ∈ jointStateDomain S) : 0 ∈ jointTangentChartDomain q := by
  intro s
  simpa using hq.2.1 s

/-- The chart covers every admissible joint state relative to any admissible center. -/
theorem bijOn_jointTangentChart {q : Valuation S × Valuation S} (hq : q ∈ jointStateDomain S) :
    BijOn (jointTangentChart q) (jointTangentChartDomain q) (jointStateDomain S) := by
  refine ⟨?_, (isometry_jointTangentChart q).injective.injOn, ?_⟩
  · intro h hh
    refine ⟨mem_univ _, hh, ?_⟩
    change ∑ s, (q.2 s + h.2.val s) = 1
    rw [Finset.sum_add_distrib, hq.2.2, mem_frequencyTangent.mp h.2.property, add_zero]
  · intro z hz
    have ht : z.2 - q.2 ∈ frequencyTangent S := by
      rw [mem_frequencyTangent]
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, hz.2.2, hq.2.2, sub_self]
    refine ⟨(z.1 - q.1, ⟨z.2 - q.2, ht⟩), ?_, ?_⟩
    · intro s
      change 0 < q.2 s + (z.2 s - q.2 s)
      simpa using hz.2.1 s
    · change q + (z - q) = z
      exact add_sub_cancel _ _

variable [DecidableEq S] (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)

/-- The common equilibrium valuations, with their unique lifted frequency in the simplex. -/
theorem normalizedDrift_eq_zero_iff_exists_joint :
    normalizedDrift T β v = 0 ↔ ∃ x : PositiveSimplex S, jointDrift T β (v, x.val) = 0 := by
  rw [normalizedDrift_eq_zero_iff]
  constructor
  · intro hv
    let x : PositiveSimplex S := ⟨propensity T β v, propensity_mem_positiveSimplex T β v⟩
    exact ⟨x, (jointDrift_eq_zero_iff T β v x).2 ⟨hv, rfl⟩⟩
  · rintro ⟨x, hx⟩
    exact ((jointDrift_eq_zero_iff T β v x).1 hx).1

/-- The normalized Jacobian in terms of the assessment's actual derivative. -/
def normalizedJacobian : Module.End ℝ (Valuation S) :=
  (fderiv ℝ (assessment T β) v - ContinuousLinearMap.id ℝ _).toLinearMap

theorem fderiv_normalizedDrift_eq_normalizedJacobian :
    (fderiv ℝ (normalizedDrift T β) v).toLinearMap = normalizedJacobian T β v := by
  rw [normalizedJacobian, (hasFDerivAt_normalizedDrift T β v).fderiv, (hasFDerivAt_assessment T β v).fderiv]

/-- Differentiating the identically unit total choice probability gives zero total change. -/
theorem fderiv_propensity_mem_frequencyTangent (h : Valuation S) :
    fderiv ℝ (propensity T β) v h ∈ frequencyTangent S := by
  have dp := ((contDiff_propensity T β).differentiable (by simp) v).hasFDerivAt
  have ds := HasFDerivAt.fun_sum (u := Finset.univ) (fun s _ => hasFDerivAt_pi'.mp dp s)
  have hc : (fun u : Valuation S => ∑ s, propensity T β u s) = fun _ => 1 :=
    funext (sum_propensity T β)
  rw [hc] at ds
  have he := DFunLike.congr_fun (ds.unique (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) v)) h
  simpa [sum_apply] using he

/-- The lower-left derivative block with its intrinsic codomain. -/
def propensityTangentDerivative : Valuation S →ₗ[ℝ] frequencyTangent S :=
  LinearMap.codRestrict (frequencyTangent S) (fderiv ℝ (propensity T β) v).toLinearMap
    (fderiv_propensity_mem_frequencyTangent T β v)

/-- The actual ambient derivative, applied to an arbitrary ambient increment. At a zero
the factor differentiating `Λ_s / x_s` multiplies a vanishing prediction error. -/
theorem fderiv_jointDrift_at_equilibrium (hv : IsSVE T β v) (k : Valuation S × Valuation S) :
    fderiv ℝ (jointDrift T β) (v, propensity T β v) k =
      (normalizedJacobian T β v k.1, fderiv ℝ (propensity T β) v k.1 - k.2) := by
  let q := (v, propensity T β v)
  let a (z : Valuation S × Valuation S) := fun s => propensity T β z.1 s / z.2 s
  have dp := ((contDiff_propensity T β).differentiable (by simp) v).hasFDerivAt.comp q
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  have dn := ((contDiff_normalizedDrift T β).differentiable (by simp) v).hasFDerivAt.comp q
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  have da : DifferentiableAt ℝ a q := by
    apply differentiableAt_pi.mpr
    intro s
    change DifferentiableAt ℝ (fun z : Valuation S × Valuation S => propensity T β z.1 s / z.2 s) q
    have h₁ : ContDiffAt ℝ ∞ (fun z : Valuation S × Valuation S => propensity T β z.1 s) q :=
      ((contDiff_pi.mp (contDiff_propensity T β) s).comp contDiff_fst).contDiffAt
    have h₂ : ContDiffAt ℝ ∞ (fun z : Valuation S × Valuation S => z.2 s) q := by fun_prop
    exact (h₁.div h₂ (propensity_pos T β v s).ne').differentiableAt (by simp)
  have d := (da.hasFDerivAt.mul dn).prodMk (dp.sub (hasFDerivAt_snd (𝕜 := ℝ) (p := q)))
  rw [show fderiv ℝ (jointDrift T β) (v, propensity T β v) = _ from d.fderiv]
  refine Prod.ext ?_ rfl
  funext s
  change a q s * (fderiv ℝ (normalizedDrift T β) v k.1) s +
    normalizedDrift T β v s * (fderiv ℝ a q k) s = normalizedJacobian T β v k.1 s
  have ha : a q s = 1 := div_self (propensity_pos T β v s).ne'
  rw [ha, (normalizedDrift_eq_zero_iff T β v).2 hv]
  simpa using congrFun (DFunLike.congr_fun (fderiv_normalizedDrift_eq_normalizedJacobian T β v) k.1) s

/-- The endomorphism on the valuation space times the zero-sum frequency tangent. -/
def jointTangentJacobian : Module.End ℝ (Valuation S × frequencyTangent S) :=
  ((normalizedJacobian T β v).comp (LinearMap.fst ℝ _ _)).prod
    ((propensityTangentDerivative T β v).coprod (-LinearMap.id))

theorem jointTangentJacobian_embedded (h : Valuation S × frequencyTangent S) :
    jointTangentInclusion (jointTangentJacobian T β v h) =
      (normalizedJacobian T β v h.1, fderiv ℝ (propensity T β) v h.1 - h.2.val) := by
  refine Prod.ext rfl ?_
  change fderiv ℝ (propensity T β) v h.1 + -h.2.val = _
  exact (sub_eq_add_neg _ _).symm

theorem jointTangentJacobian_eq_fderiv (hv : IsSVE T β v) (h : Valuation S × frequencyTangent S) :
    jointTangentInclusion (jointTangentJacobian T β v h) =
      fderiv ℝ (jointDrift T β) (v, propensity T β v) (jointTangentInclusion h) := by
  rw [jointTangentJacobian_embedded, fderiv_jointDrift_at_equilibrium T β v hv]
  rfl

theorem differentiableAt_jointDrift_equilibrium :
    DifferentiableAt ℝ (jointDrift T β) (v, propensity T β v) :=
  ((contDiffOn_jointDrift T β).contDiffAt ((isOpen_univ.prod (isOpen_positiveFrequencyDomain S)).mem_nhds
    ⟨mem_univ _, mem_positiveFrequencyDomain.mpr (propensity_pos T β v)⟩)).differentiableAt (by simp)

end CQL
