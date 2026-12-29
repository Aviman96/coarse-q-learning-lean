module

public import CQL.Dynamics.CompetitiveNormalized
public import CQL.Equilibrium.Elementary
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Normalized chain sets in the competitive family

A countable equilibrium fiber suffices. The two applications of the
contact property have different roles. First the potential is constant,
then the drift vanishes by a compact-extrema argument. Only at that
point may the valuation coordinates be confined to equilibrium levels.
-/

@[expose] public section
noncomputable section
namespace CQL.Competitive
open Regularity Set
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {T : ReducedTree S} {β : Sensitivity} {b : S → ℝ}
variable {K : Set (Valuation S)} {v w : Valuation S}

theorem normalized_value_constant (hK : IsNormalizedChainSet T β K) (hb : Benchmark T b)
    (hβ : 0 < (β : ℝ)) (hc : (sveSet T β).Countable) (hv : v ∈ K) (hw : w ∈ K) :
    normalizedValue T β b v = normalizedValue T β b w := by
  refine hK.scalar_eq_of_contact (normalizedValue_cont T β b).continuousOn
    (normalizedRate_cont T β).continuousOn (fun p _ => normalized_derivative T β p hb hβ)
    ((hc.image (normalizedValue T β b)).dense_compl ℝ) ?_ hv hw
  intro c h
  right
  intro p _ he
  refine lt_of_le_of_ne (variance_nonneg T β p _) ?_
  intro hz
  have hp := zero_rate_equilibrium T β p hβ hz.symm
  apply h
  refine ⟨assessment T β p,hp,?_⟩
  rw [← he,normalizedValue,normalizedValue,zero_rate_policy T β p hβ hz.symm]

theorem normalized_rate_zero (hK : IsNormalizedChainSet T β K) (hb : Benchmark T b)
    (hβ : 0 < (β : ℝ)) (hc : (sveSet T β).Countable) (hv : v ∈ K) :
    normalizedRate T β v = 0 := by
  have ex : IsMinOn (normalizedValue T β b) K v :=
    fun _ hy => (normalized_value_constant hK hb hβ hc hv hy).le
  exact hK.derivative_zero_at_extremum (fun p _ =>
    normalized_derivative T β p hb hβ) hv ex.isExtrOn

theorem derivative_vanishes (hβ : 0 < (β : ℝ)) (hz : normalizedRate T β v = 0) :
    assessmentDerivative T β v (normalizedDrift T β v) = 0 := by
  funext i
  rw [assessmentDerivative_apply_logit]
  apply Finset.sum_eq_zero
  intro ω hω
  rw [← flux_eq,flux,variance_zero T β v hβ hz ω i (mem_menusFor.mp hω)]
  ring

theorem normalized_equilibrium (hK : IsNormalizedChainSet T β K) (hb : Benchmark T b)
    (hc : (sveSet T β).Countable) (hv : v ∈ K) : IsSVE T β v := by
  rcases eq_or_lt_of_le β.coe_nonneg with he | hβ
  · have ez : β = 0 := Subtype.ext he.symm
    subst β
    funext i
    exact hK.valuation_eq_of_constant_assessment
      (fun p _ => congrFun ((assessment_zero_eq T p).trans (assessment_zero_eq T v).symm) i) hv
  apply (normalizedDrift_eq_zero_iff T β v).mp
  funext i
  let f := fun p => normalizedDrift T β p i
  have hf : Continuous f := (continuous_apply i).comp (contDiff_normalizedDrift T β).continuous
  have hd (p : Valuation S) (hp : p ∈ K) (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun s => f (normalizedFlow T β s p))
        (-f (normalizedFlow T β t p)) (Ici 0) t := by
    have d := (hasFDerivAt_normalizedDrift T β _).comp_hasDerivWithinAt t
      (normalizedFlow_trajectory T β p t ht)
    have h0 := derivative_vanishes hβ (normalized_rate_zero hK hb hβ hc (hK.flow_mem hp ht))
    rw [sub_apply,h0,zero_sub] at d
    exact hasDerivWithinAt_pi.mp d i
  have extremum (p : Valuation S) (hp : p ∈ K) (ex : IsExtrOn f K p) : f p = 0 :=
    neg_eq_zero.mp (hK.derivative_zero_at_extremum (du := fun y => -f y) hd hp ex)
  obtain ⟨x,hx,hmin⟩ := hK.compact.exists_isMinOn hK.nonempty hf.continuousOn
  obtain ⟨y,hy,hmax⟩ := hK.compact.exists_isMaxOn hK.nonempty hf.continuousOn
  exact le_antisymm ((hmax hv).trans_eq (extremum y hy hmax.isExtrOn))
    ((extremum x hx hmin.isExtrOn).symm.trans_le (hmin hv))

theorem normalized_singleton (hK : IsNormalizedChainSet T β K)
    (h : ConstantCompetitivePayoffs T) (hc : (sveSet T β).Countable) :
    ∃ p, IsSVE T β p ∧ K = {p} := by
  obtain ⟨b,hb⟩ := (benchmark_iff T).mp h
  apply hK.eq_singleton_of_subsingleton
  intro v hv w hw
  funext i
  refine hK.scalar_eq_of_contact (continuous_apply i).continuousOn
    ((continuous_apply i).comp (contDiff_normalizedDrift T β).continuous).continuousOn
    (fun p _ t ht => hasDerivWithinAt_pi.mp (normalizedFlow_trajectory T β p t ht) i)
    ((hc.image (fun p => p i)).dense_compl ℝ) ?_ hv hw
  intro c hbad
  exact Or.inl fun p hp he => (hbad ⟨p,normalized_equilibrium hK hb hc hp,he⟩).elim

end CQL.Competitive
