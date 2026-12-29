module

public import CQL.Critical.Local

/-!
# The local analytic section of singular roots

Restrict the inverse of the augmented map to zero residual and
zero state determinant. Every nearby singular root, including
ones not originally chosen, belongs to the resulting section.
-/

@[expose] public section
noncomputable section
namespace CQL.Critical
open CQL.Folds Function Set Filter MeasureTheory Module
open scoped Topology
variable {ι : Type*} [Fintype ι] {g : Assessment ι} {x : Plane ι} {c l : ι → ℝ}
variable {p : Action ι} {f : Action ι → Plane ι}

structure CriticalPoint (g : Assessment ι) (p : Action ι) (x : Plane ι) : Prop where
  root : residual g p.1 p.2 x = 0
  singular : stateDet (residual g p.1 p.2) x = 0

structure SectionAt (g : Assessment ι) (p : Action ι) (x : Plane ι)
    (f : Action ι → Plane ι) : Prop where
  analytic : AnalyticAt ℝ f p
  center : f p = x
  realizes : ∀ᶠ q in 𝓝 p, CriticalPoint g q (f q)
  covers : ∀ᶠ z : Action ι × Plane ι in 𝓝 (p,x), CriticalPoint g z.1 z.2 → f z.1 = z.2

theorem CriticalPoint.extended_eq (h : CriticalPoint g p x) :
    extended g (p,x) = (p,0) :=
  Prod.ext rfl (Prod.ext h.root h.singular)

theorem CriticalPoint.scale (h : CriticalPoint g p x) :
    scaleMap g (x,p.2) = p := by
  refine Prod.ext ?_ rfl
  change x.1 - p.2 * g x = p.1
  have he : x.1 - (p.2 * g x + p.1) = 0 := h.root
  rw [sub_eq_zero.mp he,add_sub_cancel_left]

theorem CriticalPoint.section_exists (h : CriticalPoint g p x)
    (hg : ∀ y, AnalyticAt ℝ g y) (hj : foldJacobian (residual g p.1 p.2) x ≠ 0) :
    ∃ f, SectionAt g p x f := by
  obtain ⟨G,ha,h₀,hl,hr⟩ := extended_inverse hg h.root h.singular hj
  let e : Action ι → Action ι × Plane ι := fun q => (q,0)
  have he : AnalyticAt ℝ e p := analyticAt_id.prod analyticAt_const
  let s : Action ι → Plane ι := fun q => (G (e q)).2
  refine ⟨s,analyticAt_snd.comp (ha.comp (f := e) (x := p) he),congrArg Prod.snd h₀,?_,?_⟩
  · filter_upwards [he.continuousAt.eventually hr] with q hq
    have h₁ : (G (e q)).1 = q := congrArg Prod.fst hq
    have h₂ : G (e q) = (q,s q) := Prod.ext h₁ rfl
    change extended g (G (e q)) = (q,0) at hq
    rw [h₂] at hq
    exact ⟨congrArg (fun z => z.2.1) hq,congrArg (fun z => z.2.2) hq⟩
  · filter_upwards [hl] with z hz
    intro hs
    change G (extended g (z.1,z.2)) = z at hz
    rw [hs.extended_eq] at hz
    exact congrArg Prod.snd hz

end CQL.Critical
