module

public import CQL.ExpandingVariation.Splitting
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # The real spectral projection and nontriviality -/

@[expose] public section
noncomputable section
namespace CQL.ExpandingVariation
open Polynomial Isolation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (J : Module.End ℝ E)

def project : E →ₗ[ℝ] plus J :=
  (plus J).projectionOnto (nonpositive J) (complementary J)

theorem onto : Function.Surjective (project J) :=
  Submodule.projectionOnto_surjective (complementary J)

theorem fix (x : plus J) : project J x = x :=
  Submodule.projectionOnto_apply_left (complementary J) x

theorem vanish (x : E) : project J x = 0 ↔ x ∈ nonpositive J :=
  Submodule.projectionOnto_apply_eq_zero_iff (complementary J)

omit [FiniteDimensional ℝ E] in
theorem invariant {p : ℝ[X]} {x : E} (hx : x ∈ LinearMap.ker (aeval J p)) :
    J x ∈ LinearMap.ker (aeval J p) := by
  have he := interchange J p X x
  rw [aeval_X,LinearMap.mem_ker.mp hx,map_zero] at he
  exact he

theorem commutes (x : E) : (project J (J x) : E) = J (project J x) := by
  have h : x - (project J x : E) ∈ nonpositive J :=
    Submodule.sub_projection_mem (complementary J) x
  have hv := (vanish J _).mpr (invariant J h)
  rw [map_sub,map_sub,sub_eq_zero] at hv
  rw [hv]
  exact congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left (complementary J)
    (invariant J (project J x).property))

theorem observe {z : ℂ} {L : Obs E} (he : pull J L = z • L) (q : ℝ[X]) (x : E) :
    L ((aeval J q) x) = aeval z q * L x := by
  have h := Module.End.aeval_apply_of_mem_apply_eq_smul
    (p := q.map (algebraMap ℝ ℂ)) he
  rw [aeval_map_algebraMap,eval_map_algebraMap] at h
  rw [← pull_poly,h]
  rfl

theorem nonzero {z : ℂ} {L : Obs E} (hz : 0 < z.re) (hn : L ≠ 0)
    (he : pull J L = z • L) : plus J ≠ ⊥ := by
  intro h
  apply hn
  apply ContinuousLinearMap.ext
  intro x
  have hx : x ∈ nonpositive J := by
    have hc := (complementary J).sup_eq_top
    rw [h,bot_sup_eq] at hc
    rw [hc]
    exact Submodule.mem_top
  have hs := observe J he (remaining J.charpoly) x
  rw [LinearMap.mem_ker.mp hx,map_zero] at hs
  exact (mul_eq_zero.mp hs.symm).resolve_left fun hq => root_remaining hq hz

end CQL.ExpandingVariation
