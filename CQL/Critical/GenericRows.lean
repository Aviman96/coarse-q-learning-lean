module

public import CQL.Critical.ChangingWeights
public import CQL.Critical.Proper
public import CQL.Critical.TwoRows

/-!
# Generic incidence payoffs have every active dependence

The menu probabilities are fixed throughout this argument. The
witness valuation can depend on the pair of classes. Analytic
uniqueness then makes the two directions nonzero simultaneously
at some common state, for a single conull set of payoff tables.
-/

@[expose] public section
noncomputable section
namespace CQL.Critical
open CQL.Folds Set Filter MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} {i j : S}

theorem analytic_response (m : PositiveSimplex (Menu H)) (i j : S) (x : Plane S)
    (π : Incidence H → ℝ) : AnalyticAt ℝ (response m i j x) π := by
  let e : (Incidence H → ℝ) → Raw H × Plane S := fun p => (data (table m p),x)
  have he : AnalyticAt ℝ e π := by
    change AnalyticAt ℝ (fun p : Incidence H → ℝ => ((m.val,p),x)) π
    exact (analyticAt_const.prod analyticAt_id).prod analyticAt_const
  have hh := (analytic_slice (analytic_ambient (table m π) x)
    (Pi.single j 1, (0:ℝ))).comp (f := e) (x := π) he
  let L : Valuation S →L[ℝ] ℝ := ContinuousLinearMap.proj i
  apply ((L.analyticAt _).comp hh).congr
  exact Eventually.of_forall fun p => by
    have hr : (fun y => ambient (data (table m p),y)) = evaluate ⟨H,table m p⟩ :=
      funext (ambient_eq (table m p))
    change fderiv ℝ (fun y => ambient (data (table m p),y)) x (Pi.single j 1,0) i = _
    rw [hr]
    rfl

def Depends (T : ReducedTree S) : Prop :=
  ∀ i j, Active T.support i → Together T.support i j →
    ∃ x, stateMatrix (evaluate T) x i j ≠ 0

theorem depends_ae (m : PositiveSimplex (Menu H)) (μ : Measure (Incidence H → ℝ))
    [μ.IsAddHaarMeasure] : ∀ᵐ π ∂μ, Depends ⟨H,table m π⟩ := by
  unfold Depends
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases h : Active H i ∧ Together H i j
  · obtain ⟨x,π,hπ⟩ := response_witness m h.1 h.2
    filter_upwards [proper_ae μ (analytic_response m i j x) hπ] with p hp
    exact fun _ _ => ⟨x,hp⟩
  exact Eventually.of_forall fun _ h₁ h₂ => (h ⟨h₁,h₂⟩).elim

theorem analytic_entry (T : ReducedTree S) (i j : S) (x : Plane S) :
    AnalyticAt ℝ (fun y => stateMatrix (evaluate T) y i j) x := by
  let L : Valuation S →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact (L.analyticAt _).comp
    (((ContinuousLinearMap.apply ℝ (Valuation S) ((Pi.single j 1,0) : Plane S)).analyticAt _).comp
      (analytic_evaluate T x).fderiv)

theorem Depends.witness {T : ReducedTree S} (h : Depends T)
    (hi : Active T.support i) (hj : Active T.support j) (hp : Together T.support i j)
    (hne : i ≠ j) :
    ∃ a, minor (rowsDet (stateMatrix (evaluate T))) i j a ≠ 0 := by
  obtain ⟨x,hx⟩ := h i j hi hp
  obtain ⟨y,hy⟩ := h j i hj hp.symm
  obtain ⟨z,hz,hz'⟩ := simultaneous (analytic_entry T i j) (analytic_entry T j i) hx hy
  exact minor_exists _ hne z hz hz'

end CQL.Critical
