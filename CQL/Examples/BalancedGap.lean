module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The gap vector field of the balanced example

December 24, Appendix I.1, physical p. 149, lines 9497–9508.
The coordinates are the scaled valuation gaps X and Y. The constant
linear damping term is kept separate.
-/

@[expose] public section
noncomputable section
namespace CQL.Examples.BalancedExample

open Real

def g1 (x : ℝ × ℝ) : ℝ := (1 - exp x.2) / (21 * exp x.1 + 20 * exp x.2 + 1)

def g2 (x : ℝ × ℝ) : ℝ := (exp x.1 - 1) / (7 * exp x.1 + 8 * exp x.2 + 1)

def g3 (x : ℝ × ℝ) : ℝ := (exp x.2 - exp x.1) / (7 * exp x.1 + 20 * exp x.2 + 27)

/-- H before subtracting the damping ε times the identity. -/
def gapField (x : ℝ × ℝ) : ℝ × ℝ := (g1 x - g3 x, g2 x - g3 x)

end CQL.Examples.BalancedExample
