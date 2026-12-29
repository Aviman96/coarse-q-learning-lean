module

public import CQL.Core.Assessment

/-!
# Harmonic learning on an observed path

Appendix A, lines 44–52, 108–121, and 319–351 (PDF pp. 46, 48, 50–51).
The choice and reward sequences describe observations. The recursion accepts
arbitrary real rewards and initial valuations.
-/

@[expose] public section

noncomputable section

namespace CQL

/-- Strictly positive initial observation weights, one per class. -/
abbrev Prior (S : Type*) := {κ : S → ℝ // ∀ s, 0 < κ s}

variable {S : Type*}

/-- Total weight of the initial observations, denoted by `χ` in the manuscript. -/
def priorMass [Fintype S] (κ : Prior S) : ℝ := ∑ s, κ.val s

variable [DecidableEq S]

def visitIndicator (choice : ℕ → S) (k : ℕ) (s : S) : ℝ :=
  if choice k = s then 1 else 0

/-- Number of choices of `s` strictly before period `k`. -/
def visitsBefore (choice : ℕ → S) (k : ℕ) (s : S) : ℕ :=
  ((Finset.range k).filter (fun j => choice j = s)).card

/-- Gain on an observation of `s` in period `k`. -/
def gain (κ : Prior S) (choice : ℕ → S) (k : ℕ) (s : S) : ℝ :=
  1 / (κ.val s + visitsBefore choice k s + 1)

/-- Valuation immediately before the menu of period `k` is drawn. -/
def learningValuation (κ : Prior S) (v₀ : Valuation S) (choice : ℕ → S) (reward : ℕ → ℝ) :
    ℕ → Valuation S
  | 0 => v₀
  | k + 1 =>
    let v := learningValuation κ v₀ choice reward k
    fun s => v s + visitIndicator choice k s * gain κ choice k s * (reward k - v s)

variable [Fintype S]

/-- Historical class frequencies with their initial observation weights. -/
def learningFrequency (κ : Prior S) (choice : ℕ → S) (k : ℕ) : Valuation S :=
  fun s => (κ.val s + visitsBefore choice k s) / (priorMass κ + k)

/-- The sufficient-statistic coordinate `yₖ = xₖ vₖ`, with pointwise multiplication. -/
def learningStatistic (κ : Prior S) (v₀ : Valuation S) (choice : ℕ → S)
    (reward : ℕ → ℝ) (k : ℕ) : Valuation S :=
  learningFrequency κ choice k * learningValuation κ v₀ choice reward k

/-- The common gain `γ_{k+1}` for the step from period `k` to period `k+1`. -/
def commonGain (κ : Prior S) (k : ℕ) : ℝ := 1 / (priorMass κ + k + 1)

/-- Learning time `τₖ` just before the update in period `k`. -/
def learningClock (κ : Prior S) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, commonGain κ j

/-- The reduced-model formula for the valuation increment averaged before the
menu draw. Its denominator uses the observed visits before the current period. -/
def meanValuationIncrement (T : ReducedTree S) (β : Sensitivity) (κ : Prior S)
    (choice : ℕ → S) (k : ℕ) (v : Valuation S) : Valuation S :=
  fun s => gain κ choice k s * (rewardMass T β v s - propensity T β v s * v s)

end CQL
