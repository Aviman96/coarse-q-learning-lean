module

public import CQL.TransverseEscape.ExitDate
public import CQL.TransverseEscape.Gain
public import CQL.TransverseEscape.Chart

/-!
# Stopped steps and transverse errors

December 24, Appendix A, lines 2606–2626.
The matrix is the identity and the noise is zero once exit has occurred.
The error is the discrepancy in the stopped recursion. Its norm is
summed starting at the first pre-menu date `n`.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter MeasureTheory
open scoped Topology

variable {Ω U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup E]

def inBall (W : ℕ → Ω → E) (p : E) (r : ℝ) (k : ℕ) : Set Ω :=
  {x | dist (W k x) p < r}

def stoppedValue (H : ℕ → Set Ω) (n : ℕ) (Y : E → U) (W : ℕ → Ω → E)
    (k : ℕ) (x : Ω) : U :=
  Y (W (stoppedDate H n k x) x)

open scoped Classical in
def stepMatrix (H : ℕ → Set Ω) (n : ℕ) (χ : ℝ) (A : E → U →L[ℝ] U)
    (W : ℕ → Ω → E) (k : ℕ) (x : Ω) : U →L[ℝ] U :=
  if x ∈ alive H n k then euler (gain χ k) (A (W k x)) else ContinuousLinearMap.id ℝ U

def stoppedNoise (H : ℕ → Set Ω) (n : ℕ) (V : ℕ → Ω → U) (k : ℕ) (x : Ω) : U :=
  (alive H n k).indicator (V k) x

def errorStep (H : ℕ → Set Ω) (n : ℕ) (χ : ℝ) (Y : E → U) (A : E → U →L[ℝ] U)
    (W : ℕ → Ω → E) (V : ℕ → Ω → U) (k : ℕ) (x : Ω) : U :=
  stoppedValue H n Y W (k+1) x -
    stepMatrix H n χ A W k x (stoppedValue H n Y W k x) -
    gain χ k • stoppedNoise H n V k x

def normTotal (n : ℕ) (R : ℕ → Ω → U) (x : Ω) : ℝ :=
  ∑' k : ℕ, if n ≤ k then ‖R k x‖ else 0

variable {W : ℕ → Ω → E} {p : E} {r : ℝ}

theorem inBall_known {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    (hw : ∀ i, StronglyMeasurable[ℱ i] (W i)) (k : ℕ) :
    MeasurableSet[ℱ k] (inBall W p r k) :=
  measurableSet_lt ((hw k).dist stronglyMeasurable_const).measurable measurable_const

omit [NormedAddCommGroup E] in
theorem error_stopped {H : ℕ → Set Ω} {n k : ℕ} {x : Ω} {χ : ℝ}
    {Y : E → U} {A : E → U →L[ℝ] U} {V : ℕ → Ω → U}
    (hx : x ∉ alive H n k) : errorStep H n χ Y A W V k x = 0 := by
  classical
  simp only [errorStep, stoppedValue, stopped_date_after hx, stepMatrix, ite_eq_right hx,
    ContinuousLinearMap.id_apply, sub_self, stoppedNoise, indicator_of_notMem hx, smul_zero]

end CQL.TransverseEscape
