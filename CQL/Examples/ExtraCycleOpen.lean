module

public import CQL.Equilibrium.ScaledCirculant
public import CQL.Examples.ExtraCycleDerivative

/-!
# E.9 on the two fixed supports

The needed circulant identities are evaluated only at the centers and
at sensitivity one. Each neighborhood has one common finite threshold
for all its reduced trees.
-/

@[expose] public section
noncomputable section
namespace CQL.ExtraCycle

theorem singleton_family (z : ℝ) (hz : z ∈ Set.Ioo (-1 : ℝ) 0) :
    Scaled.Family (singletonTree z).parameters := by
  refine Scaled.circulant_family (singletonTree z) (z / 2) (z * ((1 : Sensitivity) : ℝ) / 16)
    (((1 : Sensitivity) : ℝ) / 8) (singleton_assessment z 1 _) (singleton_derivative z 1 _) ?_ ?_
  · simpa using div_neg_of_neg_of_pos hz.2 (by norm_num : (0 : ℝ) < 16)
  · norm_num

theorem ternary_family (h : ℝ) (hh : 0 < h) :
    Scaled.Family (ternaryTree h).parameters := by
  refine Scaled.circulant_family (ternaryTree h) (h / 4) (-h * ((1 : Sensitivity) : ℝ) / 64)
    (3 * ((1 : Sensitivity) : ℝ) / 16) (ternary_assessment h 1 _) (ternary_derivative h 1 _) ?_ ?_
  · simpa using div_neg_of_neg_of_pos (neg_neg_of_pos hh) (by norm_num : (0 : ℝ) < 64)
  · norm_num

end CQL.ExtraCycle
