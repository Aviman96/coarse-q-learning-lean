module

public import CQL.RankingClocks.Benchmark

/-! # A proper payoff hyperplane for every fixed positive distribution -/

@[expose] public section
noncomputable section
namespace CQL.RankingClocks
open Set MeasureTheory
open scoped Classical
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

def form (p : Parameters H) (a : Selector H) : (Incidence H → ℝ) →ₗ[ℝ] ℝ where
  toFun u := ∑ m, p.mass m * u ⟨m,a m⟩
  map_add' u v := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem checked_coefficient (p : Parameters H) {a b : Selector H} {m : Menu H}
    (h : a m ≠ b m) :
    (form p a - form p b) (Pi.single (⟨m,a m⟩ : Incidence H) 1) = p.mass m := by
  let i : Incidence H := ⟨m,a m⟩
  have he (f : Selector H) :
      form p f (Pi.single i 1) = p.mass m * (Pi.single i 1 : Incidence H → ℝ) ⟨m,f m⟩ := by
    change (∑ w, p.mass w * (Pi.single i 1 : Incidence H → ℝ) ⟨w,f w⟩) = _
    apply Finset.sum_eq_single m
    · intro w _ hw
      have hn : (⟨w,f w⟩ : Incidence H) ≠ i := fun e => hw (congrArg Sigma.fst e)
      rw [Pi.single_eq_of_ne hn,mul_zero]
    · simp
  have hn : (⟨m,b m⟩ : Incidence H) ≠ i := by
    intro e
    exact h (eq_of_heq (Sigma.mk.inj e).2).symm
  rw [LinearMap.sub_apply,he,he,Pi.single_eq_same,Pi.single_eq_of_ne hn,mul_one,mul_zero,sub_zero]

theorem fixed_mass (p : Parameters H) {a b : Selector H} (h : a ≠ b) :
    ∃ L : (Incidence H → ℝ) →ₗ[ℝ] ℝ, L ≠ 0 ∧
      ∀ π, selectorWelfare {p with payoff := π} a = selectorWelfare {p with payoff := π} b ↔
        π ∈ LinearMap.ker L := by
  refine ⟨form p a - form p b,?_,fun π => ?_⟩
  · obtain ⟨m,hm⟩ : ∃ m, a m ≠ b m := by simpa only [ne_eq,funext_iff,not_forall] using h
    intro he
    have hc := checked_coefficient p hm
    rw [he,LinearMap.zero_apply] at hc
    exact (p.mass_pos m).ne hc
  · rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    rfl

end CQL.RankingClocks
