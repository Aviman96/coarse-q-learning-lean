module

public import CQL.Dynamics.HighSingletonSelection
public import CQL.Dynamics.SingletonSelection

/-! Main Theorem 5 and Proposition 2, physical pp. 22–23. The common finite
threshold is chosen before the sensitivity and the initial state. -/
@[expose] public section
noncomputable section

open Finset Filter
open scoped Topology
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

/-- Main Theorem 5, with a single selected path for the stability and limit claims. -/
theorem main_high_singletons (h : Assumptions T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z > B,
      ∃ (path : Sensitivity → Valuation S) (v : Valuation S) (q : ChoiceProfile T.support),
        (∀ β, (∀ u, IsSVE (shift T z) β u ↔ u = path β) ∧
          GloballyAsymptoticallyStable (jointStateDomain S) (IsJointTrajectoryOn (shift T z) β)
            (path β,propensity (shift T z) β (path β))) ∧
        Tendsto path atTop (𝓝 v) ∧ Tendsto (fun β => logitProfile T.support β (path β)) atTop (𝓝 q) ∧
        IsVE (shift T z) v q ∧ ∃ (ω : Menu T.support) (i j : S), 2 ≤ ω.val.card ∧ i ≠ j ∧
          Maximizes T.support v ω i ∧ Maximizes T.support v ω j ∧ 0 < q.val ω i ∧ 0 < q.val ω j := by
  refine ⟨cutoff T h,cutoff_nonnegative T h,?_⟩
  intro z hz
  obtain ⟨path,v,q,unique,limit⟩ := selected_limit T h hz
  refine ⟨path,v,q,fun β => ⟨unique β,?_⟩,limit⟩
  obtain ⟨p,hp,_,_,stable⟩ := globalStability T h hz β
  rwa [(unique β p).1 hp] at stable

/-- Equal singleton probabilities and inclusion monotonicity imply the full
menu support used in Appendix D.5 under the maintained singleton assumption. -/
theorem monotoneMenus_of_equal (h : Assumptions T)
    (equal : ∀ i j : S, mass0 T {i} = mass0 T {j})
    (mono : ∀ ω ν : Finset S, ω ⊆ ν → mass0 T ω ≤ mass0 T ν) : ∃ m : ℝ, MonotoneMenus T m := by
  obtain ⟨i⟩ := T.support.nonempty_class
  refine ⟨mass0 T {i},⟨?_,fun j => equal j i,(mass0_pos_iff T _).2 (h.singleton i),mono⟩⟩
  intro ω hω
  obtain ⟨j,hj⟩ := hω
  apply (mass0_pos_iff T ω).1
  exact ((mass0_pos_iff T _).2 (h.singleton j)).trans_le (mono {j} ω (singleton_subset_iff.mpr hj))

/-- Main Proposition 2 for every ordinary VE under the two stated menu-mass assumptions. -/
theorem main_total_indifference (h : Assumptions T)
    (equal : ∀ i j : S, mass0 T {i} = mass0 T {j})
    (mono : ∀ ω ν : Finset S, ω ⊆ ν → mass0 T ω ≤ mass0 T ν) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z > B, ∀ v q, IsVE (shift T z) v q → ∀ i j : S, v i = v j := by
  obtain ⟨m,full⟩ := monotoneMenus_of_equal T h equal mono
  exact ⟨2*magnitude T/m^2,div_nonneg (mul_nonneg (by norm_num) (magnitude_nonneg T)) (sq_nonneg _),
    fun _ hz _ _ eq => all_equal T h full hz eq⟩

end CQL.HighSingleton
