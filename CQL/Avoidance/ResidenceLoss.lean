module

public import CQL.Avoidance.TailControl
public import CQL.Avoidance.Residence
public import CQL.Avoidance.Telescope
import Mathlib.Tactic.Linarith

/-!
# A late history retaining both residence and maximal control
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter Isolation MeasureTheory ProbabilityTheory

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℕ mΩ} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {W : ℕ → Ω → E} {u : Ω → ℕ → E} {p : E} {r r₀ η M : ℝ} {m : ℕ}

def active (W : ℕ → Ω → E) (p : E) (r : ℝ) (k : ℕ) :=
  {ω | dist (W k ω) p < r}

omit [IsProbabilityMeasure P] in
theorem intersection_loss {U G H : Set Ω} {c : ℝ}
    (hg : P.real (U ∩ Gᶜ) ≤ c/2 * P.real U)
    (hh : P.real (U ∩ Hᶜ) ≤ c/2 * P.real U) :
    P.real (U ∩ (G ∩ H)ᶜ) ≤ c * P.real U := by
  rw [compl_inter,inter_union_distrib_left]
  exact (measureReal_union_le _ _).trans ((add_le_add hg hh).trans_eq (by ring))

theorem retain_history (hw : ∀ k, Measurable[F k] (W k))
    (hu : ∀ k, Measurable (fun ω => u ω k))
    (hp : 0 < P.real (resident W p r m)) (hr : r ≤ r₀) (hη : 0 < η) (hη' : η ≤ 1/2)
    (hb : ∀ {n : ℕ} {U}, 0 < n → MeasurableSet[F n] U →
      P.real (U ∩ (quiet u n (M * scale n))ᶜ) ≤ η/2 * P.real U) :
    ∀ᶠ n in atTop, ∀ ρ > 0, ∃ U G, MeasurableSet[F n] U ∧ 0 < P.real U ∧
      (∀ i ∈ U, ∀ j ∈ U, dist (W n i) (W n j) ≤ ρ) ∧
      (∀ k ≥ n, P.real (U ∩ (active W p r₀ k)ᶜ) ≤ P.real U / 4) ∧
      MeasurableSet G ∧ P.real (U ∩ Gᶜ) ≤ η * P.real U ∧
      ∀ ω ∈ G, (∀ k ≥ n, dist (W k ω) p < r) ∧
        ∀ k ≥ n, ‖u ω k - u ω n‖ ≤ M * scale n := by
  filter_upwards [residence_cell hw hp (half_pos hη),eventually_ge_atTop m,
    eventually_gt_atTop 0] with n he hn hn'
  intro ρ hρ
  obtain ⟨U,hU,hp',hd,hl⟩ := he ρ hρ
  refine ⟨U,resident W p r m ∩ quiet u n (M * scale n),hU,hp',hd,?_,
    (resident_known hw p r m).inter (quiet_known hu _ _),intersection_loss hl (hb hn' hU),?_⟩
  · intro k hk
    have hu' : U ∩ (active W p r₀ k)ᶜ ⊆ U ∩ (resident W p r m)ᶜ :=
      fun ω h => ⟨h.1,fun h' => h.2 ((resident_iff.mp h' k (hn.trans hk)).trans_le hr)⟩
    exact (measureReal_mono hu').trans
      (hl.trans (by linarith [mul_le_mul_of_nonneg_right hη' hp'.le]))
  · rintro ω ⟨h₁,h₂⟩
    exact ⟨fun k hk => resident_iff.mp h₁ k (hn.trans hk),h₂⟩

end CQL.Avoidance
