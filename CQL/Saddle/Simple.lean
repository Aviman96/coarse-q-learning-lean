module

public import CQL.Saddle.Kernel
public import CQL.Dynamics.LocalSpectrum

/-!
# Algebraic simplicity for the complex root multiset
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open Matrix
open scoped Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Blocks ι}
open Polynomial

theorem Nonresonant.count_zero (h : Nonresonant A)
    (hd : A.det = 0) : (complexCharacteristicRoots A.toLin').count 0 = 1 := by
  rw [complexCharacteristicRoots,aroots_def,count_roots]
  have e := eq_rootMultiplicity_map (p := A.toLin'.charpoly)
    (algebraMap ℝ ℂ).injective (0 : ℝ)
  rw [map_zero] at e
  exact e.symm.trans (h.simple hd)

end CQL.Saddle
