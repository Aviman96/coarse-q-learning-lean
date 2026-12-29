module

public import CQL.SingularIndex.Bounds
public import CQL.IndexSymmetry.Application
import Mathlib.Tactic.FinCases

/-! # Separation throughout the straight interpolation in the full valuation space -/

@[expose] public section
noncomputable section
namespace CQL.SingularIndex
open WitnessTree WitnessJets SparseBox Filter Real
open scoped Topology ContDiff

abbrev residual : State → State := Regularity.residual model 1

def comparison (x : State) : State :=
  Sum.elim (coord (quadratic k (project x))) (fun a => x (.inr a) - fixed center a)

theorem comparison_smooth : ContDiff ℝ ∞ comparison := by
  apply contDiff_pi.mpr
  rintro (i|a)
  · fin_cases i <;>
      simp [comparison,coord,quadratic,quadT,quadX,project] <;> fun_prop
  · exact (contDiff_apply ℝ (fun _ : Label => ℝ) (.inr a)).sub contDiff_const

theorem comparison_zero : comparison origin = 0 := by
  ext s
  rcases s with i|a
  · fin_cases i <;> simp [comparison,origin,coord,quadratic,quadT,quadX]
  · exact sub_self _

theorem residual_aux (v : State) (a : Key) :
    residual v (.inr a) = v (.inr a) - fixed center a := by
  change v (.inr a) - assessment _ _ _ _ = _
  rw [show assessment model 1 v (.inr a) = _ from aux_assessment center v a]

theorem auxiliary_elimination (v : State) (t : ℝ)
    (h : residual v + t • (comparison v - residual v) = 0) :
    v = embed center (project v) := by
  ext s
  rcases s with i|a
  · fin_cases i <;> rfl
  · have hh := congrFun h (.inr a)
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Pi.zero_apply,
      residual_aux,comparison,Sum.elim_inr,sub_self,smul_zero,add_zero] at hh
    exact sub_eq_zero.mp hh

theorem separation : IndexSymmetry.LocalSeparation comparison residual origin := by
  have hc : Continuous project := by unfold project; fun_prop
  have ht : Tendsto project (𝓝 origin) (𝓝 0) := hc.continuousAt
  filter_upwards [ht.eventually leading] with v hv
  intro t h₁ h₂
  have he := auxiliary_elimination v t h₂
  by_cases hz : project v = 0
  · exact he.trans (congrArg (embed center) hz)
  obtain ⟨i,hi⟩ := hv hz
  have hr : coord (values (project v)) i = factor center v (.inl i) * residual v (.inl i) := by
    rw [← rows_center,← he]
    exact row_eq center v i
  rw [hr] at hi
  exact (separated (factor_pos ..) hi h₁ (congrFun h₂ (.inl i))).elim

end CQL.SingularIndex
