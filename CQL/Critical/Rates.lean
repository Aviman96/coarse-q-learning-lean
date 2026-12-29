module

public import CQL.Critical.Section
public import CQL.Folds.Fibers

/-!
# Differentiating a section along the payoff action

The columns for shifts and for scales are taken from the same
linear response. Equality of two sensitivity differentials then
forces equality of assessments at every common pivot.
-/

@[expose] public section
noncomputable section
namespace CQL.Critical
open CQL.Folds Function Set Filter MeasureTheory Module
open scoped Topology
variable {ι : Type*} [Fintype ι] {g : Assessment ι} {x : Plane ι} {c l : ι → ℝ}
variable {p : Action ι} {f : Action ι → Plane ι}

theorem SectionAt.responds (h : SectionAt g p x f) (hg : ∀ y, AnalyticAt ℝ g y) :
    Responds g p x (fderiv ℝ f p) := by
  have hh := h.analytic.differentiableAt.hasFDerivAt
  have hg' := (hg _).differentiableAt.hasFDerivAt.comp p hh
  have hl := hh.fst
  have hr := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).mul hg').add
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have he : (fun q => (f q).1) =ᶠ[𝓝 p] fun q => q.2 * g (f q) + q.1 :=
    h.realizes.mono fun _ hq => sub_eq_zero.mp hq.root
  have hu := hl.unique (hr.congr_of_eventuallyEq he)
  intro d
  rw [residual_derivative (hg _).differentiableAt]
  have hw : (fderiv ℝ f p d).1 =
      p.2 * fderiv ℝ g (f p) (fderiv ℝ f p d) + d.2 * g (f p) + d.1 := by
    have h₀ := DFunLike.congr_fun hu d
    change (fderiv ℝ f p d).1 =
      p.2 * fderiv ℝ g (f p) (fderiv ℝ f p d) + g (f p) * d.2 + d.1 at h₀
    rw [mul_comm d.2]
    exact h₀
  rw [h.center] at hw
  rw [hw]
  abel

def level (f : Action ι → Plane ι) (q : Action ι) := (f q).2

theorem SectionAt.level (h : SectionAt g p x f) :
    AnalyticAt ℝ (Critical.level f) p := analyticAt_snd.comp h.analytic

theorem SectionAt.rate (h : SectionAt g p x f) (d : Action ι) :
    fderiv ℝ (Critical.level f) p d = (fderiv ℝ f p d).2 := by
  have he := h.analytic.differentiableAt.hasFDerivAt.snd
  change HasFDerivAt (Critical.level f) _ p at he
  rw [he.fderiv]
  rfl

variable [DecidableEq ι] {y : Plane ι} {k : Action ι → Plane ι} {i : ι}

theorem SectionAt.matching (h : SectionAt g p x f) (h' : SectionAt g p y k)
    (hg : ∀ z, AnalyticAt ℝ g z) (hj : Good (residual g p.1 p.2))
    (hr : rowsDet (stateMatrix g) (write (x,p.2) i 0) ≠ 0)
    (he : fderiv ℝ (Critical.level f) p = fderiv ℝ (Critical.level k) p) :
    g x i = g y i := by
  have hx : CriticalPoint g p x := h.center ▸ h.realizes.self_of_nhds
  have hy : CriticalPoint g p y := h'.center ▸ h'.realizes.self_of_nhds
  have eq (d : Action ι) : (fderiv ℝ f p d).2 = (fderiv ℝ k p d).2 := by
    rw [← h.rate,he,h'.rate]
  have hs := (h.responds hg).shift (hg x).differentiableAt hx.singular hr
  apply mul_right_cancel₀ hs
  rw [← (h.responds hg).scale hg hx.singular (hj x hx.root hx.singular),eq,eq (Pi.single i 1,0)]
  exact (h'.responds hg).scale hg hy.singular (hj y hy.root hy.singular) i

end CQL.Critical
