module

public import CQL.Examples.ExtraCycleOpen
public import CQL.Examples.ExtraCycleSpectrum

/-! # The alternative support patterns in the instability footnote -/

@[expose] public section
noncomputable section
namespace CQL.MinimumSizes

open ExtraCycle

theorem singleton_pattern (z : ℝ) (hz : z ∈ Set.Ioo (-1:ℝ) 0) :
    (singletonTree z).support.menus = {AB, BC, AC, {0}, {1}, {2}} ∧
    Scaled.Family (singletonTree z).parameters ∧
    ∀ β : Sensitivity, -16/(3*z) < (β:ℝ) →
      Stationary (singletonTree z) β (fun _ => z/2) ∧ Counts (singletonTree z) β (fun _ => z/2) 2 :=
  ⟨singleton_support,singleton_family z hz,fun β hb =>
    ⟨(intermediate_singletons z β hz).1,singleton_unstable z β hz hb⟩⟩

theorem ternary_pattern (h : ℝ) (hh : 0 < h) :
    (ternaryTree h).support.menus = {AB, BC, AC, ABC} ∧
    Scaled.Family (ternaryTree h).parameters ∧
    ∀ β : Sensitivity, 64/(3*h) < (β:ℝ) →
      Stationary (ternaryTree h) β (fun _ => h/4) ∧ Counts (ternaryTree h) β (fun _ => h/4) 2 :=
  ⟨ternary_support,ternary_family h hh,fun β hb =>
    ⟨(ternary_without_singletons h β hh).1,ternary_unstable h β hh hb⟩⟩

end CQL.MinimumSizes
