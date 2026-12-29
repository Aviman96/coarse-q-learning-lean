module

public import CQL.InfiniteMenus.Mixture

/-!
# Moments under the two successive mixtures

An induced second moment suffices for the signed integral identities.
A uniform primitive second-moment bound implies the induced hypothesis.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace CQL.InfiniteMenus

def Square (ν : Measure ℝ) (M₂ : ℝ) : Prop :=
  Integrable (fun r : ℝ => r ^ 2) ν ∧ (∫ r : ℝ, r ^ 2 ∂ν) ≤ M₂

theorem Square.first {ν : Measure ℝ} [IsProbabilityMeasure ν] {M₂ : ℝ}
    (h : Square ν M₂) : Integrable (fun r : ℝ => r) ν :=
  ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr h.1).integrable one_le_two

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {K : Kernel Z ℝ}
  {f : ℝ → ℝ} {M₂ : ℝ}

theorem integrate (h : Integrable f (K ∘ₘ μ)) :
    ∫ r, f r ∂K ∘ₘ μ = ∫ z, ∫ r, f r ∂K z ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at h ⊢
  exact Kernel.integral_comp h

theorem integrable_average (h : Integrable f (K ∘ₘ μ)) :
    Integrable (fun z => ∫ r, f r ∂K z) μ := by
  rw [Measure.comp_eq_comp_const_apply] at h
  exact h.integral_comp

theorem Square.compose [IsProbabilityMeasure μ] (h : ∀ z, Square (K z) M₂) :
    Square (K ∘ₘ μ) M₂ := by
  have hm : StronglyMeasurable (fun r : ℝ => r ^ 2) := (by fun_prop : Measurable _).stronglyMeasurable
  have hi : Integrable (fun z => ∫ r : ℝ, r ^ 2 ∂K z) μ :=
    (integrable_const M₂).mono' hm.integral_kernel.aestronglyMeasurable <|
      .of_forall fun z => by
        rw [Real.norm_of_nonneg (integral_nonneg fun r : ℝ => sq_nonneg r)]
        exact (h z).2
  have hs : Integrable (fun r : ℝ => r ^ 2) (K ∘ₘ μ) := by
    refine (Measure.integrable_comp_iff hm.aestronglyMeasurable).mpr
      ⟨.of_forall fun z => (h z).1,?_⟩
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hi
  refine ⟨hs, ?_⟩
  rw [integrate hs]
  simpa using integral_mono hi (integrable_const M₂) (fun z => (h z).2)

namespace Data

variable {A S : Type*} [MeasurableSpace A] [DecidableEq S] (D : Data Z A S)

/-- The moment condition on the induced experiment, only where observed. -/
def Moments (M₂ : ℝ) : Prop :=
  ∀ p : PhysicalMenu S, 0 < D.mass p → ∀ s ∈ p.val, Square (D.mix p s) M₂

theorem moments_of_primitive (h : ∀ a, Square (D.reward a) M₂) : D.Moments M₂ := by
  intro p hp s _
  let := D.posterior_probability hp
  apply Square.compose
  intro z
  rw [row,Kernel.comp_apply]
  exact Square.compose h

def average (s : S) (z : Z) :=
  ∫ a, ∫ r : ℝ, r ∂D.reward a ∂D.implement s z

def payoff (p : PhysicalMenu S) (s : S) :=
  (∫ z in D.cell p, D.average s z ∂D.state) / D.mass p

variable {D} (h : D.Moments M₂) {p : PhysicalMenu S} {s : S}
  (hp : 0 < D.mass p) (hs : s ∈ p.val)

include h hp hs in
theorem Moments.first : Integrable (fun r : ℝ => r) (D.mix p s) := by
  let := D.mix_probability hp s
  exact (h p hp s hs).first

include h hp hs in
theorem Moments.row_mean :
    (fun z => ∫ r : ℝ, r ∂D.row s z) =ᵐ[D.posterior p] D.average s := by
  filter_upwards [Measure.ae_integrable_of_integrable_comp (h.first hp hs)] with z hz
  exact integrate (K := D.reward) (μ := D.implement s z) hz

include h hp hs in
theorem Moments.integrable :
    Integrable (D.average s) (D.state.restrict (D.cell p)) := by
  rw [D.restrict_eq]
  exact ((integrable_average (h.first hp hs)).congr (h.row_mean hp hs)).smul_measure
    ENNReal.ofReal_ne_top

include h hp hs in
theorem Moments.mean : (∫ r : ℝ, r ∂D.mix p s) = D.payoff p s := by
  rw [mix,integrate (h.first hp hs),integral_congr_ae (h.row_mean hp hs),posterior,
    integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, payoff, div_eq_inv_mul]
  rfl

variable [Fintype S]

include h in
theorem Moments.nonneg : 0 ≤ M₂ := by
  obtain ⟨p,hp⟩ := D.finite.exists_supported
  obtain ⟨s,hs⟩ := p.property
  exact (integral_nonneg (μ := D.mix p s) fun r : ℝ => sq_nonneg r).trans (h p hp s hs).2

include h in
theorem Moments.finite (p : PhysicalMenu S) (s : S) : Square (D.finite.law p s) M₂ := by
  change Square (D.law p s) M₂
  rw [law]
  split
  · rename_i hps
    exact h p hps.1 s hps.2
  · exact ⟨integrable_dirac (by simp), by simpa using h.nonneg⟩

end Data
end CQL.InfiniteMenus
