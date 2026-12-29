module

public import CQL.PeriodRegion.Flow

/-!
# Points with a positive return

This set includes equilibria. For each of its points, the entire
trajectory exists by concatenation and its range is compact.
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter AnalyticFlow
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {D : Set E} {F : E → E} {x y : E} {s t : ℝ}

def returning (D : Set E) (F : E → E) : Set E :=
  {z | ∃ p > (0:ℝ), Reaches D F z p z}

theorem transfer (hF : AnalyticOnNhd ℝ F D) (hr : Reaches D F x t y)
    (hx : x ∈ returning D F) : y ∈ returning D F := by
  obtain ⟨p,hp,he⟩ := hx
  refine ⟨p,hp,?_⟩
  have h := ((backwards hr).add hF he).add hF hr
  rwa [show -t+p+t = p by ring] at h

theorem return_multiple (hF : AnalyticOnNhd ℝ F D) (hr : Reaches D F x t x)
    (n : ℕ) : Reaches D F x (n*t) x := by
  induction n with
  | zero => simpa using Reaches.zero F hr.start
  | succ n ih => simpa only [Nat.cast_succ,add_mul,one_mul] using ih.add hF hr

theorem all_times (hF : AnalyticOnNhd ℝ F D) (hx : x ∈ returning D F) (t : ℝ) :
    (x,t) ∈ domain D F := by
  obtain ⟨p,hp,he⟩ := hx
  obtain ⟨n,hn⟩ := exists_nat_gt (|t| / p)
  have ht := abs_lt.mp ((div_lt_iff₀ hp).mp hn)
  rcases le_total 0 t with hh | hh
  · exact domain_mono_time (return_multiple hF he n).mem_domain
      (mem_uIcc_of_le hh ht.2.le)
  exact domain_mono_time (backwards (return_multiple hF he n)).mem_domain
    (mem_uIcc_of_ge ht.1.le hh)

theorem periodic_extension (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (hx : x ∈ returning D F) :
    ∃ γ : ℝ → E, Entire D F γ ∧ γ 0 = x ∧ IsCompact (range γ) ∧
      ∃ p > (0:ℝ), Function.Periodic γ p := by
  let γ (t : ℝ) := flow D F (x,t)
  have he : Entire D F γ := by
    constructor
    · rintro _ ⟨t,rfl⟩
      exact (reaches_flow (all_times hF hx t)).finish
    · exact fun t _ => (hasDerivAt_flow hD hF (all_times hF hx t)).hasDerivWithinAt
  obtain ⟨p,hp,hr⟩ := hx
  have h0 : γ 0 = x := flow_zero hF hr.start
  have hper := he.periodic_of_return hF (t := p) (by rwa [h0])
  refine ⟨γ,he,h0,?_,p,hp,hper⟩
  rw [Subset.antisymm (period_image hp hper 0) (image_subset_range _ _)]
  exact isCompact_Icc.image he.continuous

end CQL.PeriodRegion
