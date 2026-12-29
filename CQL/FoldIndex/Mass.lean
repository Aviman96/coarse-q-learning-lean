module

public import CQL.FoldIndex.Families
import Mathlib.Analysis.Analytic.Constructions

/-!
# Tilting the probability vector

The raw factor is the ratio of two partition functions. The tilt
changes only supported menu masses. Every real parameter gives a
strictly positive mass vector of total mass one.
-/

@[expose] public section
noncomputable section
namespace CQL.FoldIndex
open Folds Set Filter Regularity Regularity.Continuation
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {T : ReducedTree S} {β : Sensitivity} {v : Valuation S}

variable (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) (t : ℝ)

def part (ω : Menu T.support) : ℝ := logitDenom 1 (t • v) ω.val

theorem part_pos (ω : Menu T.support) : 0 < part T v t ω :=
  denom_pos _ _ (T.support.menu_ne _ ω.property)

theorem part_at (ω : Menu T.support) : part T v β ω = logitDenom β v ω.val := by
  simp [part,logitDenom]

theorem part_analytic (ω : Menu T.support) :
    AnalyticAt ℝ (fun s => part T v s ω) t := by
  simp only [part,logitDenom,NNReal.coe_one,one_mul,Pi.smul_apply,smul_eq_mul]
  exact Finset.analyticAt_fun_sum _ fun _ _ => (analyticAt_id.fun_mul analyticAt_const).rexp'

def tilt (ω : Menu T.support) : ℝ :=
  T.parameters.mass ω * (part T v β ω / part T v t ω)

theorem tilt_pos (ω : Menu T.support) : 0 < tilt T β v t ω :=
  mul_pos (T.parameters.mass_pos ω) (div_pos (part_pos T v β ω) (part_pos T v t ω))

theorem tilt_at (ω : Menu T.support) : tilt T β v β ω = T.parameters.mass ω := by
  rw [tilt,div_self (part_pos T v β _).ne',mul_one]

theorem tilt_analytic (ω : Menu T.support) :
    AnalyticAt ℝ (fun s => tilt T β v s ω) t :=
  analyticAt_const.fun_mul
    (analyticAt_const.fun_div (part_analytic T v t ω) (part_pos T v t ω).ne')

def normalizer := ∑ ω, tilt T β v t ω

theorem normalizer_pos : 0 < normalizer T β v t := by
  let _ := T.support.nonempty_menu
  exact Finset.sum_pos (fun ω _ => tilt_pos T β v t ω) Finset.univ_nonempty

theorem normalizer_at : normalizer T β v β = 1 := by
  simp only [normalizer,tilt_at,T.parameters.sum_mass]

theorem normalizer_analytic : AnalyticAt ℝ (normalizer T β v) t :=
  Finset.analyticAt_fun_sum _ fun ω _ => tilt_analytic T β v t ω

def tilted : PositiveSimplex (Menu T.support) :=
  ⟨fun ω => tilt T β v t ω / normalizer T β v t,
    fun ω => div_pos (tilt_pos T β v t ω) (normalizer_pos T β v t),by
      rw [← Finset.sum_div]
      exact div_self (normalizer_pos T β v t).ne'⟩

theorem tilted_at : tilted T β v β = mass T := by
  apply Subtype.ext
  funext ω
  simp [tilted,tilt_at,normalizer_at,mass]

theorem tilted_analytic :
    AnalyticAt ℝ (fun s => (tilted T β v s).val) t := by
  apply analyticAt_pi_iff.mpr
  intro ω
  exact (tilt_analytic T β v t ω).fun_div (normalizer_analytic T β v t)
    (normalizer_pos T β v t).ne'

theorem tilted_tendsto : Tendsto (tilted T β v) (𝓝 (β:ℝ)) (𝓝 (mass T)) := by
  rw [← tilted_at T β v]
  exact tendsto_subtype_rng.mpr (tilted_analytic T β v β).continuousAt.tendsto

end CQL.FoldIndex
