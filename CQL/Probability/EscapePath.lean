module

public import CQL.Welfare.RelabeledOrbits
public import CQL.Examples.CyclingPlane
public import CQL.Probability.StableSelection
public import CQL.Dynamics.SufficientCoordinates

/-!
# Historical and realized sufficient statistics in three fixed class names

December 24, Main Theorem 7(iii) and E.2, pp. 26–27 and 96–98.
The state uses the retained prior and the pre-menu history. The draw
records the selected class and that class's realized reward contribution.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace CQL.Cycling.Robust
open Probability

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  (D : ObjectiveModel A S) (e : D.ActiveClass ≃ Classes)
  (X : Draws Ω A S) (κ : Prior S) (v₀ : Valuation S)

def escapeState (n : ℕ) (x : Ω) : State :=
  jointToSufficient (TableRelabel.state e (jointObservationState D X κ v₀ x n))

def escapeDraw (n : ℕ) (x : Ω) : State :=
  (fun i => choiceIndicator X n (e.symm i).val x,
   fun i => indicatedReward X n (e.symm i).val x)

def escapeJump (L : State →L[ℝ] (ℝ × ℝ)) (n : ℕ) (x : Ω) : ℝ × ℝ :=
  L (escapeDraw D e X n x - escapeState D e X κ v₀ n x)

def escapePosition (L : State →L[ℝ] (ℝ × ℝ)) (p : State) (n : ℕ) (x : Ω) : ℝ × ℝ :=
  L (escapeState D e X κ v₀ n x - p)

end CQL.Cycling.Robust
