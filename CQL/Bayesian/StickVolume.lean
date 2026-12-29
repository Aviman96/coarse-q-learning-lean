module

public import CQL.Bayesian.StickRadius
public import CQL.Bayesian.BetaMass
public import CQL.Bayesian.Rescaling

/-!
# The independent head and tail event

An exact product probability is available before mapping to the
simplex. The event is contained in the inverse image of the required
ball for every center on the closed simplex.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Thickness
open ProbabilityTheory MeasureTheory Set
variable {Y : Type*} [DecidableEq Y] [Fintype Y] {s : Finset Y} {i : Y}
    {q z a : Y → ℝ} {μ : Measure (Y → ℝ)} {r : ℝ}

theorem independent_window (hi : i ∉ s) (hs : s.Nonempty)
    (ha : ∀ j, 0 < a j) (hμ : Dirichlet a s μ)
    (hq : Center (insert i s) q) (hz : Center s z)
    (he : ∀ j ∈ s, (1-q i)*z j = q j) (hr : 0 < r) (hr' : r ≤ 1) :
    (betaMeasure (a i) (massOn a s)).real (window (q i) r) *
        μ.real (region s z (radius (q i) r)) ≤
      (stickLaw i (a i) (massOn a s) μ).real (region (insert i s) q r) := by
  have := isProbabilityMeasureBeta (ha i) (mass_pos ha hs)
  have := hμ.probability ha
  rw [← measureReal_prod_prod,stickLaw,measureReal_def,measureReal_def,
    Measure.map_apply (measurable_stick _) (measurable_region _ _ _)]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  exact stick_mem hi hq hz he hr hr' ht hx

def Thick (a : Y → ℝ) (s : Finset Y) (μ : Measure (Y → ℝ)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ q, Center s q → ∀ r : ℝ, 0 < r → r ≤ 1 →
    C * r ^ degree a s ≤ μ.real (region s q r)

theorem Thick.insert (hi : i ∉ s) (hs : s.Nonempty)
    (ha : ∀ j, 0 < a j) (hμ : Dirichlet a s μ) (h : Thick a s μ) :
    Thick a (insert i s) (stickLaw i (a i) (massOn a s) μ) := by
  obtain ⟨C,hC,h⟩ := h
  have hd := degree_nonneg a hs
  have hm := mass_pos ha hs
  have hB := factor_pos (ha i) hm (degree a s)
  refine ⟨factor (a i) (massOn a s) (degree a s) * (1/4:ℝ) ^ degree a s * C / 4,
    by positivity, ?_⟩
  intro q hq r hr hr'
  have hb := hq.1 i (Finset.mem_insert_self i s)
  have hb' := hq.le (Finset.mem_insert_self i s)
  obtain ⟨z,hz,he⟩ := hq.split hi hs
  rw [degree_insert _ hi,cancel_residual hb' hr]
  refine le_trans ?_ (independent_window hi hs ha hμ hq hz he hr hr')
  have hp := radius_pos hb' hr
  exact mul_le_mul (window_mass (ha i) hm hd (degree_bound a s) hb hb' hr hr')
    (h z hz _ hp (radius_le hb' hr)) (by positivity) measureReal_nonneg

end CQL.Bayesian.Thickness
