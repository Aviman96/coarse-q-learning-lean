module

public import CQL.Critical.Sensitivity
public import CQL.Folds.GenericMap

/-!
# An inverse chart for the varying singular point

The action parameters are left unchanged by the map. Its remaining
coordinates are the state residual and its state determinant. On
the slice with parameters fixed this is exactly the fold test.
-/

@[expose] public section
noncomputable section
namespace CQL.Critical
open CQL.Folds Function Set Filter MeasureTheory Module
open scoped Topology
variable {ι : Type*} [Fintype ι] {g : Assessment ι} {x : Plane ι} {c l : ι → ℝ}
open scoped ContDiff
variable {p : Action ι}

def family (g : Assessment ι) (z : Action ι × Plane ι) :=
  residual g z.1.1 z.1.2 z.2

def extended (g : Assessment ι) (z : Action ι × Plane ι) :=
  (z.1,foldMap (residual g z.1.1 z.1.2) z.2)

theorem analytic_family (hg : ∀ y, AnalyticAt ℝ g y) (z : Action ι × Plane ι) :
    AnalyticAt ℝ (family g) z := by
  have ha : AnalyticAt ℝ Prod.fst z := analyticAt_fst
  have hb : AnalyticAt ℝ Prod.snd z := analyticAt_snd
  exact (analyticAt_fst.comp hb).sub
    (((analyticAt_snd.comp ha).mul ((hg _).comp hb)).add (analyticAt_fst.comp ha))

theorem analytic_extended (hg : ∀ y, AnalyticAt ℝ g y) (z : Action ι × Plane ι) :
    AnalyticAt ℝ (extended g) z :=
  analyticAt_fst.prod ((analytic_family hg z).prod (state_parameters (analytic_family hg z)))

theorem extended_injective (hg : ∀ y, AnalyticAt ℝ g y)
    (hj : foldJacobian (residual g p.1 p.2) x ≠ 0) :
    Injective (fderiv ℝ (extended g) (p,x)) := by
  let V := foldMap (residual g p.1 p.2)
  let A := fderiv ℝ (extended g) (p,x)
  have he := (analytic_extended hg (p,x)).differentiableAt.hasFDerivAt
  have ha : ∀ z, (A z).1 = z.1 := by
    have hh := (hasFDerivAt_fst (𝕜 := ℝ) (p := extended g (p,x))).comp (p,x) he
    have hid := hh.unique (hasFDerivAt_fst (𝕜 := ℝ) (p := (p,x)))
    intro z
    exact DFunLike.congr_fun hid z
  have hb : ∀ y, (A (0,y)).2 = fderiv ℝ V x y := by
    have hw := he.comp (f := fun y : Plane ι => (p,y)) x (hasFDerivAt_prodMk_right p x)
    have hh := (hasFDerivAt_snd (𝕜 := ℝ) (p := extended g (p,x))).comp x hw
    change HasFDerivAt V _ x at hh
    rw [hh.fderiv]
    intro y
    rfl
  suffices hi : ∀ z, A z = 0 → z = 0 by
    intro u v huv
    exact sub_eq_zero.mp (hi (u-v) (by rw [map_sub]; exact sub_eq_zero.mpr huv))
  rintro ⟨q,y⟩ hq
  have h₀ : q = 0 := (ha (q,y)).symm.trans (congrArg Prod.fst hq)
  subst q
  have hy : y = 0 := by
    apply foldJacobian_ne_zero_iff.mp hj
    change fderiv ℝ V x y = fderiv ℝ V x 0
    rw [← hb,hq,map_zero]
    rfl
  rw [hy]
  rfl

theorem extended_inverse (hg : ∀ y, AnalyticAt ℝ g y)
    (hx : residual g p.1 p.2 x = 0) (hd : stateDet (residual g p.1 p.2) x = 0)
    (hj : foldJacobian (residual g p.1 p.2) x ≠ 0) :
    ∃ G : Action ι × Plane ι → Action ι × Plane ι, AnalyticAt ℝ G (p,0) ∧
      G (p,0) = (p,x) ∧ (∀ᶠ z in 𝓝 (p,x), G (extended g z) = z) ∧
      (∀ᶠ z in 𝓝 (p,(0:Plane ι)), extended g (G z) = z) := by
  have ha := analytic_extended hg (p,x)
  let L := fderiv ℝ (extended g) (p,x)
  have hn : LinearMap.det L.toLinearMap ≠ 0 :=
    (onto_iff _).mp (LinearMap.injective_iff_surjective.mp (extended_injective hg hj))
  let e := L.toContinuousLinearEquivOfDetNeZero hn
  have he : HasFDerivAt (extended g) e.toContinuousLinearMap (p,x) := by
    rw [show e.toContinuousLinearMap = L from L.coe_toContinuousLinearEquivOfDetNeZero hn]
    exact ha.differentiableAt.hasFDerivAt
  have hw : (ω : ℕ∞ω) ≠ 0 := by simp
  have hc : ContDiffAt ℝ ω (extended g) (p,x) := ha.contDiffAt
  have hz : extended g (p,x) = (p,0) := Prod.ext rfl (Prod.ext hx hd)
  refine ⟨hc.localInverse he hw,?_,?_,?_,?_⟩
  · rw [← hz]
    exact (hc.to_localInverse he hw).analyticAt
  · rw [← hz]
    exact hc.localInverse_apply_image he hw
  · exact (hc.hasStrictFDerivAt he hw).eventually_left_inverse
  · rw [← hz]
    exact (hc.hasStrictFDerivAt he hw).eventually_right_inverse

end CQL.Critical
