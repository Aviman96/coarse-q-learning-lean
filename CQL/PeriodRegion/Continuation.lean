module

public import CQL.PeriodRegion.Saturated
public import CQL.Math.CompactSemiflow

/-!
# Continuation inside a compact saturated set

An open domain of finite solution segments gives a common small time on
a compact subset. Concatenation stays in the set and therefore does not
require a global extension of the field.
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter AnalyticFlow Persistence
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {D K : Set E} {F : E → E} {x : E} {s t : ℝ}

theorem uniform_time (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (hk : IsCompact K) (hs : K ⊆ D) :
    ∃ δ > (0:ℝ), ∀ x ∈ K, (x,δ) ∈ domain D F := by
  have he : K ×ˢ ({0} : Set ℝ) ⊆ domain D F := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    change t = 0 at ht
    subst t
    exact (Reaches.zero F (hs hx)).mem_domain
  obtain ⟨U,V,_,hv,hU,hV,h⟩ := generalized_tube_lemma hk isCompact_singleton
    (isOpen_domain hD hF) he
  obtain ⟨δ,hd,hδ⟩ := ((hv.eventually_mem (hV (mem_singleton 0))).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0)) |>.and self_mem_nhdsWithin).exists
  exact ⟨δ,hδ,fun _ hx => h (show _ ∈ U ×ˢ V from ⟨hU hx,hd⟩)⟩

theorem Saturated.forward (ha : Saturated D F K) (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (hk : IsCompact K) (hs : K ⊆ D) (hx : x ∈ K) {t : ℝ} (ht : 0 ≤ t) :
    (x,t) ∈ domain D F := by
  obtain ⟨δ,hδ,he⟩ := uniform_time hD hF hk hs
  have hr (n : ℕ) : (x,(n:ℝ)*δ) ∈ domain D F := by
    induction n with
    | zero => simpa using (Reaches.zero F (hs hx)).mem_domain
    | succ n ih =>
      have h := reaches_flow ih
      have hh := h.add hF (reaches_flow (he _ (ha h hx)))
      simpa only [Nat.cast_succ,add_mul,one_mul] using hh.mem_domain
  obtain ⟨n,hn⟩ := exists_nat_gt (t / δ)
  exact domain_mono_time (hr n) (mem_uIcc_of_le ht ((div_lt_iff₀ hδ).mp hn).le)

theorem Saturated.forward_solution (ha : Saturated D F K)
    (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (hk : IsCompact K) (hs : K ⊆ D) (hx : x ∈ K) :
    Solution K F (fun t => flow D F (x,t)) :=
  ⟨fun _ ht => ha (reaches_flow (ha.forward hD hF hk hs hx ht)) hx,
   fun _ ht => (hasDerivAt_flow hD hF (ha.forward hD hF hk hs hx ht)).hasDerivWithinAt⟩

end CQL.PeriodRegion
