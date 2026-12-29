module

public import CQL.Bayesian.Priors
import Mathlib.Tactic.Ring

/-!
# A finite experiment for the myopic policy

An observation has a menu, an independent signal and a table of potential
outcomes. The table is integrated out except for the entry at the chosen
class. The law of this entry is the prescribed law at the incidence.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian
open MeasureTheory

variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y]
    {T : ReducedTree S} {H : MenuSupport S}

abbrev Draw (α : Law (Selector H)) (Y : Type*) :=
  Menu H × α.Live × (S → Y)

def prescribed {α : Law (Selector H)} (d : Draw α Y) : S := (d.2.1.val d.1).val

namespace Model
variable (D : Model T Y) (α : Law (Selector T.support))

def experiment : Law (Draw α Y) where
  mass d := T.parameters.mass d.1 * α.liveLaw.mass d.2.1 *
    (Law.product (D.actual d.1)).mass d.2.2
  nonneg d := mul_nonneg (mul_nonneg (T.parameters.mass_pos _).le
    (α.liveLaw.nonneg _)) ((Law.product (D.actual d.1)).nonneg _)
  total := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, Law.total, mul_one]
    exact T.parameters.sum_mass

theorem experiment_eval (f : Menu T.support → α.Live → Y → ℝ)
    (s : Menu T.support → α.Live → S) :
    ∑ d : Draw α Y, (D.experiment α).mass d * f d.1 d.2.1 (d.2.2 (s d.1 d.2.1)) =
      ∑ ω, T.parameters.mass ω * ∑ z : α.Live, α.liveLaw.mass z *
        ∑ y, (D.actual ω (s ω z)).mass y * f ω z y := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Law.product_eval (D.actual ω) (s ω z) (f ω z),Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  change T.parameters.mass ω * α.liveLaw.mass z * (Law.product (D.actual ω)).mass g *
    f ω z (g (s ω z)) = _
  ring

theorem experiment_fixed (f : Menu T.support → α.Live → ℝ) :
    ∑ d : Draw α Y, (D.experiment α).mass d * f d.1 d.2.1 =
      ∑ ω, T.parameters.mass ω * ∑ z : α.Live, α.liveLaw.mass z * f ω z := by
  simpa only [← Finset.sum_mul,Law.total,one_mul] using
    D.experiment_eval α (fun ω z _ => f ω z) (fun ω z => (z.val ω).val)

variable {α} {σ : ChoiceProfile T.support}

theorem experiment_arm (h : Marginals α σ) (s : S) (f : Menu T.support → Y → ℝ) :
    ∑ d : Draw α Y, (D.experiment α).mass d *
      (if prescribed d = s then f d.1 (d.2.2 s) else 0) =
      ∑ ω, T.parameters.mass ω * σ.val ω s *
        ∑ y, (D.actual ω s).mass y * f ω y := by
  rw [show (∑ d : Draw α Y, (D.experiment α).mass d *
      (if prescribed d = s then f d.1 (d.2.2 s) else 0)) = _ from
    D.experiment_eval α (fun ω z y => if (z.val ω).val = s then f ω y else 0) (fun _ _ => s)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← signal_marginals h ω s, mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases he : (z.val ω).val = s <;> simp [he]

theorem experiment_support (h : Marginals α σ) (d : Draw α Y)
    (hd : 0 < (D.experiment α).mass d) :
    0 < (D.pool σ (prescribed d)).mass (d.2.2 (prescribed d)) := by
  refine (D.pool_positive _ _ _).mpr ⟨d.1,?_,?_⟩
  · rw [← signal_marginals h]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun z : α.Live =>
      α.liveLaw.mass z * (if (z.val d.1).val = prescribed d then 1 else 0))
      (fun z _ => mul_nonneg (α.liveLaw.nonneg z) (by split <;> norm_num))
      (Finset.mem_univ d.2.1))
    simpa [prescribed] using (show 0 < α.liveLaw.mass d.2.1 from d.2.1.property)
  · refine lt_of_le_of_ne ((D.actual _ _).nonneg _) ?_
    intro he
    have hz : (Law.product (D.actual d.1)).mass d.2.2 = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (prescribed d)) he.symm
    exact hd.ne' (by simp [experiment,hz])

end Model
end CQL.Bayesian
