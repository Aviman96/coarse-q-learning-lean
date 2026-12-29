module

public import CQL.Critical.GenericRows
public import CQL.Critical.Irreducible
public import CQL.Critical.Axes

/-!
# Generic propagation of all active reset cofactors

A row with only one menu is constant in the valuation variables.
Its scale cannot be a pivot. Propagation from a pivot reaches every
active class on a connected co-occurrence graph.
-/

@[expose] public section
noncomputable section
namespace CQL.Critical
open CQL.Folds Set Filter MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} {i j : S}
open Module
variable {T : ReducedTree S}

theorem inactive_matrix (hi : ¬Active T.support i) (x : Plane S) (j : S) :
    stateMatrix (evaluate T) x i j = 0 := by
  let L : Valuation S →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he : L ∘ evaluate T = fun _ => assessment T 1 0 i :=
    funext fun y => constant_assessment hi (y.2 • y.1) 0
  have hd := L.hasFDerivAt.comp x (analytic_evaluate T x).differentiableAt.hasFDerivAt
  rw [he] at hd
  have hh := hd.unique (hasFDerivAt_const _ _)
  exact congrArg (fun A : Plane S →L[ℝ] ℝ => A (Pi.single j 1,0)) hh

theorem inactive_reset (hi : ¬Active T.support i) (x : Rows (Plane S) S) :
    rowsDet (stateMatrix (evaluate T)) (write x i 0) =
      rowsDet (stateMatrix (evaluate T)) x := by
  unfold rowsDet
  congr 1
  ext k r
  by_cases hk : k = i
  · subst k
    simp [write,matrixRows,inactive_matrix hi]
  simp [write,matrixRows,hk]

def Pivots (T : ReducedTree S) (p : Valuation S × Valuation S) : Prop :=
  ∀ x, scaleMap (evaluate T) x = p → rowsDet (stateMatrix (evaluate T)) x = 0 →
    ∀ i, Active T.support i → rowsDet (stateMatrix (evaluate T)) (write x i 0) ≠ 0

theorem pivots_ae (hc : HighSingleton.Connected T) (hg : Depends T)
    (μ : Measure (Valuation S × Valuation S)) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, (∀ i, 0 < p.2 i) → Pivots T p := by
  have hf : finrank ℝ (Rows (Plane S) S) = finrank ℝ (Valuation S × Valuation S) + 1 := by
    simp only [Rows,Plane,Valuation,finrank_prod,finrank_self]
    omega
  have hl : ContDiff ℝ 1 (scaleMap (evaluate T)) :=
    contDiff_iff_contDiffAt.mpr fun x => (analytic_scale (analytic_evaluate T) x).contDiffAt
  have ha := analytic_rows (analytic_evaluate T)
  filter_upwards [pivot_ae μ hf (rowsDet_separate _) (rowsDet_zero _) ha hl,
    switch_ae μ hf (rowsDet_separate _) ha hl] with p hp hs
  intro hpos x hx hd j hj
  obtain ⟨i,hi⟩ := hp x hx hd
  have hactive : Active T.support i := by
    by_contra hn
    exact hi ((inactive_reset hn x).trans hd)
  let P (k : S) := rowsDet (stateMatrix (evaluate T)) (write x k 0) ≠ 0
  refine propagate (P := P) hc hactive hi ?_ hj
  intro a b haa hbb hab hne
  refine hs a b hne (hg.witness haa hbb hab hne) x hx hd ?_
  have h : x.2 = p.2 := congrArg Prod.snd hx
  rw [h]
  exact (hpos b).ne'

end CQL.Critical
