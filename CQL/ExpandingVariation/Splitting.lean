module

public import CQL.ExpandingVariation.Factors
public import Mathlib.LinearAlgebra.Projection

/-! # Real expanding and complementary generalized subspaces -/

@[expose] public section
noncomputable section
namespace CQL.ExpandingVariation
open Polynomial

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (J : Module.End ℝ E)

omit [FiniteDimensional ℝ E] in
theorem bezout {p q : ℝ[X]} (h : IsCoprime p q) :
    ∃ a b : ℝ[X], ∀ x : E, (aeval J a) ((aeval J p) x) + (aeval J b) ((aeval J q) x) = x := by
  obtain ⟨a,b,he⟩ := h
  refine ⟨a,b,fun x => ?_⟩
  have hh := DFunLike.congr_fun (congrArg (aeval J) he) x
  rw [map_add,map_mul,map_mul,map_one] at hh
  exact hh

omit [FiniteDimensional ℝ E] in
theorem interchange (p q : ℝ[X]) (x : E) :
    (aeval J p) ((aeval J q) x) = (aeval J q) ((aeval J p) x) := by
  have h := congrArg (aeval J) (mul_comm p q)
  rw [map_mul,map_mul] at h
  exact DFunLike.congr_fun h x

omit [FiniteDimensional ℝ E] in
theorem decomposition {p q : ℝ[X]} (h : IsCoprime p q) (he : aeval J (p*q) = 0) :
    IsCompl (LinearMap.ker (aeval J p)) (LinearMap.ker (aeval J q)) := by
  obtain ⟨a,b,hab⟩ := bezout J h
  refine ⟨Submodule.disjoint_def.mpr ?_,codisjoint_iff.mpr ?_⟩
  · intro x hp hq
    have hh := hab x
    rw [LinearMap.mem_ker.mp hp,LinearMap.mem_ker.mp hq,map_zero,map_zero,add_zero] at hh
    exact hh.symm
  · refine eq_top_iff.mpr fun x _ => ?_
    have hpq : (aeval J p) ((aeval J q) x) = 0 := by
      rw [map_mul] at he
      exact DFunLike.congr_fun he x
    refine Submodule.mem_sup.mpr ⟨_,LinearMap.mem_ker.mpr ?_,_,LinearMap.mem_ker.mpr ?_,
      (add_comm _ _).trans (hab x)⟩
    · rw [interchange J p b,hpq,map_zero]
    · rw [interchange J q a,interchange J q p,hpq,map_zero]

/-- Every occurrence on the indicated side contributes its full real
quadratic. These are generalized kernels, including repeated roots. -/
def plus : Submodule ℝ E := LinearMap.ker (aeval J (positive J.charpoly))

def nonpositive : Submodule ℝ E := LinearMap.ker (aeval J (remaining J.charpoly))

theorem annihilation :
    aeval J (positive J.charpoly * remaining J.charpoly) = 0 := by
  obtain ⟨q,hq⟩ := divides (LinearMap.charpoly_monic J)
  rw [hq,map_mul,LinearMap.aeval_self_charpoly,zero_mul]

theorem complementary : IsCompl (plus J) (nonpositive J) :=
  decomposition J (separated _) (annihilation J)

theorem preimage {x : E} (hx : x ∈ plus J) : ∃ y, J y + y = x := by
  obtain ⟨a,b,hab⟩ := bezout J (away J.charpoly)
  have he := hab x
  rw [LinearMap.mem_ker.mp hx,map_zero,zero_add,interchange J b,
    map_add,aeval_X,map_one] at he
  exact ⟨aeval J b x,he⟩

end CQL.ExpandingVariation
