module

public import CQL.ComponentGeometry.Degree
public import CQL.ThreeArguments.Homotopy
public import CQL.FoldIndex.Families

/-!
# The enlarged box and the printed homotopy

December 24, lines 2809–2822, equation (B.5). Interpolating the
incidence payoffs realizes the whole homotopy as ordinary residuals.
Their finite zero sets may include critical points. All degrees use
the original enlarged box throughout the interpolation.
-/

@[expose] public section
noncomputable section
namespace CQL.ComponentGeometry
open Set Direct Degree Regularity FoldIndex ThreeArguments
open scoped Classical
variable {S : Type*} [Fintype S] [DecidableEq S]
  (T : ReducedTree S) (β : Sensitivity)

theorem outerBox_bounded : Bornology.IsBounded (outerBox T) := by
  have hc : IsCompact (Icc (fun s => payoffMin T s - 1) (fun s => payoffMax T s + 1)) :=
    isCompact_Icc
  exact hc.isBounded.subset fun _ hv => ⟨fun i => (hv i).1.le,fun i => (hv i).2.le⟩

def pathTree (c : Valuation S) (t : ℝ) : ReducedTree S :=
  varyPayoff T (fun i => (1 - t) * c i.2.val + t * T.parameters.payoff i)

theorem path_assessment (c : Valuation S) (t : ℝ) (v : Valuation S) :
    assessment (pathTree T c t) β v = (1 - t) • c + t • assessment T β v := by
  funext i
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    assessment_eq_weightedSum,assessment_eq_weightedSum]
  calc
    _ = ∑ ω ∈ menusFor T.support i, conditionalWeight T β v i ω *
        ((1 - t) * c i + t * payoff0 T ω.val i) := by
      refine Finset.sum_congr rfl fun ω hω => ?_
      rw [payoff0_of_mem (pathTree T c t) ω.property (mem_menusFor.mp hω),
        payoff0_of_mem T ω.property (mem_menusFor.mp hω)]
      rfl
    _ = _ := by
      simp only [mul_add,mul_left_comm (conditionalWeight T β v i _) t,
        Finset.sum_add_distrib,← Finset.sum_mul,sum_conditionalWeight,one_mul,Finset.mul_sum]

theorem path_residual (c : Valuation S) (t : ℝ) :
    Regularity.residual (pathTree T c t) β = H T β c t := by
  funext v
  rw [Regularity.residual,path_assessment]
  rfl

variable {T} {c : Valuation S} {t : ℝ}

/-- The degree is computed in the ambient valuation space even if every
payoff interval collapses. The margin is uniform along the whole path. -/
theorem path_degree (hc : c ∈ payoffBox T) (ht : t ∈ Icc (0 : ℝ) 1) :
    (∀ v ∈ frontier (outerBox T), 1 ≤ ‖H T β c t v‖) ∧
    HasDegree (H T β c t) (outerBox T) 1 ∧
    degreeOn (pathTree T c t) β (outerBox T) = 1 := by
  obtain ⟨ha,hb⟩ := degree_on_path β hc ht
  have hd : HasDegree (H T β c t) (outerBox T) 1 := ⟨ha,1,one_pos,hb⟩
  refine ⟨fun _ => boundary β hc ht,hd,?_⟩
  have hf : Disjoint (sveSet (pathTree T c t) β) (frontier (outerBox T)) := by
    refine disjoint_left.mpr fun v hv hq => ?_
    have he : Regularity.residual (pathTree T c t) β v = 0 := sub_eq_zero.mpr hv
    rw [path_residual] at he
    exact clear_frontier T β hc ht hq he
  rw [← path_residual] at hd
  exact (degreeOn_correct _ _ hf).unique hd

/-- At the original tree both the open-set degree and the unfiltered
sum over the full fiber equal one at every sensitivity. -/
theorem ambient (T : ReducedTree S) (β : Sensitivity) :
    HasDegree (Regularity.residual T β) (outerBox T) 1 ∧
    degreeOn T β (outerBox T) = 1 ∧
    ∑ p ∈ (finite_all_fibers T β).toFinset, equilibriumIndex T β p = 1 := by
  have hd := (path_degree β (assessment_mem_payoffBox T β 0)
    (right_mem_Icc.mpr zero_le_one)).2.1
  rw [(endpoints T β _).2] at hd
  exact ⟨hd,ambient_degree T β,total_degree T β⟩

end CQL.ComponentGeometry
