module

public import CQL.WitnessTree.Lift
public import CQL.WitnessJets.Application
import Mathlib.Tactic.NormNum

/-! # Exact central equations at sensitivity one -/

@[expose] public section
noncomputable section
namespace CQL.WitnessTree

open WitnessJets Real Regularity.Continuation

theorem top_center (t x y : ℝ) : topRow center t x y = T t x y := by
  let v := embed center (t,x,y)
  have he (a : Key) : v (.inr a) = fixed center a := rfl
  change row center v 0 = _
  rw [(rows _ _).1,block_at_center v (i := 0) (h := 0) (by decide) he,
    block_at_center v (i := 0) (h := 3) (by decide) he,
    block_at_center v (i := 0) (h := 4) (by decide) he]
  have hb : (center.2 : ℝ) = 1 := by simp [center]
  norm_num [T,score,group,mainPay,v,hb,coord]

theorem left_center (t x : ℝ) : leftRow center t x = X t x := by
  let v := embed center (t,x,0)
  have he (a : Key) : v (.inr a) = fixed center a := rfl
  change row center v 1 = _
  rw [(rows _ _).2.1,block_at_center v (i := 1) (h := 1) (by decide) he,
    block_at_center v (i := 1) (h := 3) (by decide) he]
  have hb : (center.2 : ℝ) = 1 := by simp [center]
  norm_num [X,score,group,mainPay,v,hb,coord]

theorem right_center (t y : ℝ) : rightRow center t y = X t y := by
  let v := embed center (t,0,y)
  have he (a : Key) : v (.inr a) = fixed center a := rfl
  change row center v 2 = _
  rw [(rows _ _).2.2,block_at_center v (i := 2) (h := 2) (by decide) he,
    block_at_center v (i := 2) (h := 4) (by decide) he]
  have hb : (center.2 : ℝ) = 1 := by simp [center]
  norm_num [X,score,group,mainPay,v,hb,coord]

def model := tree center
def origin : State := embed center 0

theorem origin_sve : IsSVE model 1 origin := by
  change IsSVE (tree center) center.2 (embed center (0,0,0))
  rw [reduced,top_center,left_center,right_center]
  exact ⟨T_zero,X_zero,X_zero⟩

theorem center_reduction (v : State) :
    IsSVE model 1 v ↔ v = embed center (project v) ∧
      T (project v).1 (project v).2.1 (project v).2.2 = 0 ∧
      X (project v).1 (project v).2.1 = 0 ∧ X (project v).1 (project v).2.2 = 0 := by
  have he := reduced center (project v).1 (project v).2.1 (project v).2.2
  rw [top_center,left_center,right_center] at he
  constructor
  · intro h
    have hu := necessary_lift (p := center) h
    refine ⟨hu,he.mp ?_⟩
    exact hu ▸ h
  · rintro ⟨hu,hh⟩
    exact hu.symm ▸ he.mpr hh

end CQL.WitnessTree
