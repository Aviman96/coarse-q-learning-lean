module

public import CQL.CorankOne.Moments
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The class and menu dimension bounds -/

@[expose] public section
noncomputable section
namespace CQL.CorankOne
open Module

theorem rank_of_constant {I : Type*} [Fintype I] (hn : Nonempty I)
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : (I → ℝ) →ₗ[ℝ] V) (hl : L (fun _ => 1) = 0) :
    finrank ℝ (LinearMap.range L) ≤ Fintype.card I - 1 := by
  have hp : 0 < finrank ℝ (LinearMap.ker L) := by
    refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨fun _ => 1,hl⟩,?_⟩
    intro he
    obtain ⟨i⟩ := hn
    exact one_ne_zero (show (1:ℝ) = 0 from congrArg (fun x : LinearMap.ker L => x.val i) he)
  have he := L.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at he
  omega

variable {S : Type*} [Fintype S] [DecidableEq S]
    (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)

def responseRank : ℕ := finrank ℝ (LinearMap.range (fderiv ℝ (assessment T β) v).toLinearMap)

theorem corank_le : corank T β v ≤ responseRank T β v := by
  apply Submodule.finrank_mono
  intro b hb
  change fderiv ℝ (Regularity.residual T β) v b = 0 at hb
  rw [residual_apply,sub_eq_zero] at hb
  exact ⟨b,hb.symm⟩

theorem rank_classes : responseRank T β v ≤ Fintype.card S - 1 :=
  rank_of_constant T.support.nonempty_class _ (constant_direction T β v).1

theorem rank_menus (hv : IsSVE T β v) :
    responseRank T β v ≤ Fintype.card (Menu T.support) - 1 := by
  apply le_trans _ (rank_of_constant T.support.nonempty_menu
    (moment T β v) (moment_one T β v hv))
  apply Submodule.finrank_mono
  rintro _ ⟨b,rfl⟩
  exact ⟨_,derivative_mean T β v hv b⟩

theorem corank_bounds (hv : IsSVE T β v) :
    corank T β v ≤ responseRank T β v ∧
    responseRank T β v ≤ min (Fintype.card S - 1) (Fintype.card (Menu T.support) - 1) :=
  ⟨corank_le T β v,le_min (rank_classes T β v) (rank_menus T β v hv)⟩

end CQL.CorankOne
