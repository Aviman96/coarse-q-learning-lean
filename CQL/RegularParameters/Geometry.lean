module

public import CQL.Folds.Embedding
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Analytic.Constructions

/-!
# Analytic level sets with class shifts

December 24, Appendix B, lines 2941–2955. If adding a parameter shift
subtracts its value from a residual, the nonlinear part relative to any
linearization is invariant under shifts. This gives an explicit analytic
change of ambient coordinates, including when the state block is singular.
-/

@[expose] public section
noncomputable section
namespace CQL.RegularParameters
open Set Filter Function
open scoped Topology

variable {E F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]

def level (U : Set E) (f : E → F) : Set E := {x | x ∈ U ∧ f x = 0}

/-- Velocities of curves in the set, with the parameter centered at zero. -/
def Velocity (M : Set E) (a v : E) : Prop :=
  ∃ γ : ℝ → E, γ 0 = a ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 0, γ t ∈ M

abbrev tangent (f : E → F) (a : E) := LinearMap.ker (fderiv ℝ f a).toLinearMap

/-- An analytic change of coordinates on the open ambient domain, taking
the level set onto the relatively open slice of its tangent subspace. -/
structure FlatChart (U : Set E) (f : E → F) (a : E) : Prop where
  open_domain : IsOpen U
  base : a ∈ level U f
  regular : Surjective (fderiv ℝ f a)
  change : ∃ φ ψ : E → E, AnalyticOnNhd ℝ φ U ∧ AnalyticOnNhd ℝ ψ U ∧
    BijOn φ U U ∧ InvOn ψ φ U U ∧ (∀ x ∈ U, fderiv ℝ f a (φ x) = f x) ∧
    BijOn φ (level U f) (U ∩ (tangent f a : Set E))
  velocities : ∀ v, Velocity (level U f) a v ↔ v ∈ tangent f a

variable {U : Set E} {f : E → F} {a : E} {j : F →L[ℝ] E}

theorem shift_derivative (ha : DifferentiableAt ℝ f a)
    (hs : ∀ c, f (a + j c) = f a - c) (c : F) :
    fderiv ℝ f a (j c) = -c := by
  have hh : HasFDerivAt (fun z => a + j z) j 0 := j.hasFDerivAt.const_add a
  have h0 : a + j 0 = a := by simp
  have he : HasFDerivAt (fun z => f (a + j z)) ((fderiv ℝ f a).comp j) 0 :=
    (show HasFDerivAt f (fderiv ℝ f a) (a + j 0) by rw [h0]; exact ha.hasFDerivAt).comp
      (f := fun z => a + j z) 0 hh
  simp_rw [hs] at he
  have hd := he.unique ((hasFDerivAt_id (𝕜 := ℝ) (0 : F)).const_sub (f a))
  exact DFunLike.congr_fun hd c

theorem shift_onto (ha : DifferentiableAt ℝ f a)
    (hs : ∀ c, f (a + j c) = f a - c) : Surjective (fderiv ℝ f a) :=
  fun c => ⟨j (-c), (shift_derivative ha hs _).trans (neg_neg _)⟩

private theorem velocities (hu : IsOpen U) (ha : a ∈ level U f)
    (hd : DifferentiableAt ℝ f a)
    (hs : ∀ x ∈ U, ∀ c, x + j c ∈ U ∧ f (x + j c) = f x - c) (v : E) :
    Velocity (level U f) a v ↔ v ∈ tangent f a := by
  change _ ↔ fderiv ℝ f a v = 0
  constructor
  · rintro ⟨γ,h0,hγ,hm⟩
    have hc : HasFDerivAt f (fderiv ℝ f a) (γ 0) := h0.symm ▸ hd.hasFDerivAt
    exact (hc.comp_hasDerivAt 0 hγ).unique
      ((hasDerivAt_const (0:ℝ) (0:F)).congr_of_eventuallyEq (hm.mono fun _ h => h.2))
  · intro hv
    let l (t : ℝ) := a + t • v
    have hl : HasDerivAt l v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add a
    have hl0 : l 0 = a := by simp [l]
    have hc : HasFDerivAt f (fderiv ℝ f a) (l 0) := by rw [hl0]; exact hd.hasFDerivAt
    have hγ := hl.add (j.hasFDerivAt.comp_hasDerivAt 0 (hc.comp_hasDerivAt 0 hl))
    rw [hv,map_zero,add_zero] at hγ
    refine ⟨fun t => l t + j (f (l t)),by simp [hl0,ha.2],hγ,?_⟩
    filter_upwards [hl.continuousAt.eventually (hu.mem_nhds (hl0.symm ▸ ha.1))] with t ht
    exact ⟨(hs _ ht _).1,(hs _ ht _).2.trans (sub_self _)⟩

theorem flatChart (hu : IsOpen U) (ha : a ∈ level U f) (hf : AnalyticOnNhd ℝ f U)
    (hs : ∀ x ∈ U, ∀ c, x + j c ∈ U ∧ f (x + j c) = f x - c) : FlatChart U f a := by
  have hd := (hf _ ha.1).differentiableAt
  have ht := fun c => (hs _ ha.1 c).2
  refine ⟨hu,ha,shift_onto hd ht,?_,velocities hu ha hd hs⟩
  let D := fderiv ℝ f a
  let r (x : E) := D x - f x
  let φ (x : E) := x + j (r x)
  let ψ (x : E) := x + j (-r x)
  have he (x : E) (hx : x ∈ U) (c : F) : r (x + j c) = r x := by
    have h : D (j c) = -c := shift_derivative hd ht c
    unfold r
    rw [map_add,h,(hs _ hx c).2]
    abel
  have hr (x : E) (hx : x ∈ U) : AnalyticAt ℝ r x :=
    (D.analyticAt x).sub (hf _ hx)
  have hm : MapsTo φ U U := fun _ hx => (hs _ hx _).1
  have hn : MapsTo ψ U U := fun _ hx => (hs _ hx _).1
  have hi : InvOn ψ φ U U := by
    constructor
    · intro x hx
      simp only [ψ,φ,he x hx,map_neg,add_neg_cancel_right]
    · intro x hx
      unfold φ ψ
      rw [he x hx,map_neg]
      abel
  have hD (x : E) (_ : x ∈ U) : D (φ x) = f x := by
    have h : D (j (r x)) = -r x := shift_derivative hd ht _
    unfold φ
    rw [map_add,h]
    unfold r
    abel
  refine ⟨φ,ψ,fun x hx => analyticAt_id.add ((j.analyticAt _).comp (hr x hx)),
    fun x hx => analyticAt_id.add ((j.analyticAt _).comp (hr x hx).neg),
    hi.bijOn hm hn,hi,hD,?_⟩
  refine (hi.mono (show level U f ⊆ U from fun _ h => h.1) inter_subset_left).bijOn ?_ ?_
  · intro x hx
    exact ⟨hm hx.1,(hD _ hx.1).trans hx.2⟩
  · intro y hy
    refine ⟨hn hy.1,?_⟩
    rw [← hD _ (hn hy.1),hi.2 hy.1]
    exact hy.2

theorem FlatChart.dimension [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : FlatChart U f a) :
    Module.finrank ℝ F + Module.finrank ℝ (tangent f a) = Module.finrank ℝ E := by
  have hi := (fderiv ℝ f a).toLinearMap.finrank_range_add_finrank_ker
  have hr : LinearMap.range (fderiv ℝ f a).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr h.regular
  rw [hr,finrank_top] at hi
  exact hi

section Projection
variable {h : P × E → F} {p : P} {x : E}

def projectionDerivative (h : P × E → F) (a : P × E) :
    tangent h a →ₗ[ℝ] P :=
  (LinearMap.fst ℝ P E).comp (tangent h a).subtype

theorem projectionDerivative_curve {γ : ℝ → P × E} {v : tangent h (p,x)}
    (hc : HasDerivAt γ v.val 0) :
    HasDerivAt (fun t => (γ t).1) (projectionDerivative h (p,x) v) 0 :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := γ 0)).comp_hasDerivAt 0 hc

theorem split_derivative (ha : DifferentiableAt ℝ h (p,x)) (dp : P) (dx : E) :
    fderiv ℝ h (p,x) (dp,dx) =
      fderiv ℝ (fun y => h (y,x)) p dp + fderiv ℝ (fun y => h (p,y)) x dx := by
  have hp := ha.hasFDerivAt.comp (f := fun y => (y,x)) p (hasFDerivAt_prodMk_left p x)
  have hx := ha.hasFDerivAt.comp (f := fun y => (p,y)) x (hasFDerivAt_prodMk_right p x)
  simp only [comp_def] at hp hx
  rw [hp.fderiv,hx.fderiv,show (dp,dx) = (dp,0) + (0,dx) by simp,map_add]
  rfl

theorem lifting (ha : DifferentiableAt ℝ h (p,x)) (dp : P) (dx : E) :
    (dp,dx) ∈ tangent h (p,x) ↔
      fderiv ℝ (fun y => h (p,y)) x dx = -fderiv ℝ (fun y => h (y,x)) p dp := by
  change fderiv ℝ h (p,x) (dp,dx) = 0 ↔ _
  rw [split_derivative ha,add_comm,eq_neg_iff_add_eq_zero]

theorem projection_iff (ha : DifferentiableAt ℝ h (p,x))
    (hs : Surjective (fderiv ℝ (fun y => h (y,x)) p)) :
    Surjective (projectionDerivative h (p,x)) ↔
      Surjective (fderiv ℝ (fun y => h (p,y)) x) := by
  constructor
  · intro ht b
    obtain ⟨dp,hp⟩ := hs (-b)
    obtain ⟨⟨⟨w,z⟩,hw⟩,he⟩ := ht dp
    change w = dp at he
    subst w
    exact ⟨z,by rw [(lifting ha dp z).mp hw,hp,neg_neg]⟩
  · intro ht dp
    obtain ⟨z,hz⟩ := ht (-fderiv ℝ (fun y => h (y,x)) p dp)
    exact ⟨⟨(dp,z),(lifting ha dp z).mpr hz⟩,rfl⟩

end Projection
end CQL.RegularParameters
