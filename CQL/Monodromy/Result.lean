module

public import CQL.Monodromy.Periodic
public import CQL.Hopf.Result

/-!
# The three transverse multipliers in the supercritical family

The multiplier statement is attached to the very same solutions
and physical periods as in the supercritical Hopf result.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Monodromy
open Real Set Filter
open scoped Topology ContDiff
variable {β : Sensitivity} {u v : JointChart} {t P : ℝ}

open Hopf

theorem cycle_multipliers {q : ℝ → Pair} (h : AttractingCycle β q P)
    (s : ℝ) : PhysicalReturn β (q s,0) P :=
  phase_return h.cycle.positive h.cycle.periodic
    (fun t => square_subset_chartDomain (h.cycle.mem t)) h.cycle.deriv s

theorem hopf_multipliers : Crossing ∧ CriticalForm ∧ RadialForm ∧
    Emerging (fun β q T => AttractingCycle β q T ∧
      ∀ s, PhysicalReturn β (q s,0) T) ∧ LocalClassification := by
  obtain ⟨hc,hf,hr,⟨q,T,⟨δ,hδ,he⟩,ha⟩,hl⟩ := supercritical_hopf
  exact ⟨hc,hf,hr,⟨q,T,⟨δ,hδ,fun β hb => ⟨he β hb,cycle_multipliers (he β hb)⟩⟩,ha⟩,hl⟩

end CQL.Cycling.Monodromy
