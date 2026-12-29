module

public import CQL.WitnessTree.Incidences
public import CQL.WitnessTree.Application
import Mathlib.Tactic.FieldSimp

/-! # Exact reduction of the objective experiment on every supported incidence -/

@[expose] public section
noncomputable section
namespace CQL.WitnessTree.Physical
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

theorem aggregate (p : Parameters H) (f : PhysicalMenu (Incidence H) → ℝ) :
    ∑ ψ, (implementation p).mass ψ * f ψ = ∑ m, p.mass m * f (pack m) := by
  change ∑ ψ, law p ψ * f ψ = _
  simp only [law,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

theorem fiber (p : Parameters H) (m : Menu H) (f : PhysicalMenu (Incidence H) → ℝ) :
    ∑ ψ : PhysicalMenu (Incidence H) with ψ.val.image label = m.val,
      (implementation p).mass ψ * f ψ = p.mass m * f (pack m) := by
  rw [Finset.sum_filter]
  have he := aggregate p (fun ψ => if ψ.val.image label = m.val then f ψ else 0)
  simpa only [mul_ite,mul_zero,class_menu,Subtype.val_inj,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] using he

theorem probability (p : Parameters H) (m : Menu H) :
    ∑ ψ : PhysicalMenu (Incidence H) with ψ.val.image label = m.val,
      (implementation p).mass ψ = p.mass m := by
  simpa using fiber p m (fun _ => 1)

theorem support_exact (p : Parameters H) (w : Finset S) :
    (∃ n : Menu (implementation p).reducedSupport,
      (implementation p).originalMenu n.val = w) ↔ w ∈ H.menus := by
  rw [← ObjectiveModel.original_mass_pos_iff]
  constructor
  · intro h
    obtain ⟨ψ,hψ,hp⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun ψ _ => (implementation p).mass_nonneg ψ)).mp h
    obtain ⟨a,ha⟩ := ψ.property
    have he := (sole_menu p a ψ).mp ⟨hp,ha⟩
    have hm : ψ.val.image label = w := (Finset.mem_filter.mp hψ).2
    rw [he,class_menu] at hm
    exact hm ▸ a.1.property
  · intro hw
    exact (p.mass_pos ⟨w,hw⟩).trans_eq (probability p ⟨w,hw⟩).symm

theorem recover (p : Parameters H) (m : Menu H) (s : S) (hs : s ∈ m.val) :
    (∑ ψ : PhysicalMenu (Incidence H) with ψ.val.image label = m.val,
      (implementation p).mass ψ *
        physicalMean (implementation p).implementation (implementation p).mean ψ s) /
        p.mass m = p.payoff ⟨m,⟨s,hs⟩⟩ := by
  rw [fiber p m (fun ψ => physicalMean (implementation p).implementation
    (implementation p).mean ψ s),mean p m s hs]
  exact mul_div_cancel_left₀ _ (p.mass_pos m).ne'

theorem reduced (p : Parameters H) (i : Incidence (implementation p).reducedSupport) :
    ∃ m : Menu H, ∃ hs : i.2.val.val ∈ m.val,
      (implementation p).originalMenu i.1.val = m.val ∧
      (implementation p).reducedTree.parameters.mass i.1 = p.mass m ∧
      (implementation p).reducedTree.parameters.payoff i = p.payoff ⟨m,⟨i.2.val.val,hs⟩⟩ := by
  let m : Menu H := ⟨(implementation p).originalMenu i.1.val,
    (support_exact p _).mp ⟨i.1,rfl⟩⟩
  have hs : i.2.val.val ∈ m.val := Finset.mem_map.mpr ⟨i.2.val,i.2.property,rfl⟩
  have hp : (implementation p).fiberMass i.1.val = p.mass m :=
    ((implementation p).fiberMass_eq_original _).trans (probability p m)
  refine ⟨m,hs,rfl,hp,?_⟩
  have he := (implementation p).reduced_incidence_mean i.1.property i.2.property
  rw [hp] at he
  exact (payoff0_of_mem (implementation p).reducedTree i.1.property i.2.property).symm.trans
    (he.trans (recover p m _ hs))

theorem example_realization :
    (∀ a : Incidence support, ∃! ψ, 0 < (implementation params).mass ψ ∧ a ∈ ψ.val) ∧
    (∀ m : Menu support, (implementation params).mass (pack m) = 1/15) ∧
    (∀ a : Incidence support, (implementation params).mean a = params.payoff a) := by
  refine ⟨fun a => ⟨pack a.1,(sole_menu params a _).mpr rfl,
    fun ψ h => (sole_menu params a ψ).mp h⟩,fun m => weight params m,fun _ => rfl⟩

end CQL.WitnessTree.Physical
