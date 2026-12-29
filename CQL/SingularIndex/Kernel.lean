module

public import CQL.SingularIndex.Motion

/-! # Exact kernel on the original valuation space -/

@[expose] public section
noncomputable section
namespace CQL.SingularIndex
open WitnessTree Module

abbrev kernel := LinearMap.ker (fderiv ℝ residual origin).toLinearMap

theorem mem_kernel (w : State) : w ∈ kernel ↔ ∀ a, w (.inr a) = 0 := by
  change fderiv ℝ residual origin w = 0 ↔ _
  constructor
  · intro h a
    exact (auxiliary_deriv w a).symm.trans (congrFun h (.inr a))
  · intro h
    funext s
    rcases s with i|a
    · exact main_deriv h i
    · exact (auxiliary_deriv w a).trans (h a)

def kernelEquiv : kernel ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun w i := w.val (.inl i)
  invFun u := ⟨Sum.elim u (fun _ => 0),(mem_kernel _).mpr (fun _ => rfl)⟩
  left_inv := by
    intro w
    apply Subtype.ext
    funext i
    rcases i with j|a
    · rfl
    · exact ((mem_kernel _).mp w.property a).symm
  right_inv := by intro; rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem corank : finrank ℝ kernel = 3 := by
  rw [kernelEquiv.finrank_eq]
  simp

theorem rank : finrank ℝ (LinearMap.range (fderiv ℝ residual origin).toLinearMap) = 15 := by
  have he := (fderiv ℝ residual origin).toLinearMap.finrank_range_add_finrank_ker
  have h : finrank ℝ State = 18 := by simp [State,Valuation,sizes.1]
  rw [h,corank] at he
  omega

end CQL.SingularIndex
