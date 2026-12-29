module

public import CQL.MenuScores.Physical
public import CQL.Probability.ObjectiveReward

/-!
# One score for each supported pair

A chosen incidence receives the actual conditional mixture of the
original reward distributions, with unchanged second-moment bound.
-/

@[expose] public section
noncomputable section

open MeasureTheory
namespace CQL.MenuScores
open Probability

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {H : MenuSupport S}

def cell (w : Menu H) : PhysicalMenu (Incidence H) :=
  ⟨w.val.attach.image (fun s => ⟨w,s⟩),
   by
     obtain ⟨s,hs⟩ := H.menu_ne _ w.property
     exact ⟨⟨w,s,hs⟩,Finset.mem_image_of_mem _ (Finset.mem_attach _ _)⟩⟩

theorem member (w : Menu H) (i : Incidence H) : i ∈ (cell w).val ↔ i.1 = w := by
  constructor
  · intro hi
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hi
    rfl
  · rcases i with ⟨u,s⟩
    change u = w → _
    rintro rfl
    exact Finset.mem_image_of_mem _ (Finset.mem_attach _ _)

theorem covered (i : Incidence H) : ∃ w, i ∈ (cell w).val :=
  ⟨i.1,(member _ _).mpr rfl⟩

theorem cell_injective : Function.Injective (cell (H := H)) := by
  intro w u e
  obtain ⟨i,hi⟩ := (cell w).property
  exact ((member w i).mp hi).symm.trans ((member u i).mp (e ▸ hi))

def separate (T : ReducedTree S) :=
  experiment T cell T.parameters.payoff

theorem mass_of_cell (T : ReducedTree S) (w : Menu T.support) :
    (separate T).mass (cell w) = T.parameters.mass w := by
  change weight T cell (cell w) = _
  simp [weight,cell_injective.eq_iff]

variable (D : ObjectiveModel A S) (R : RewardLaws A)

theorem row_mass (w : Menu D.reducedSupport) : 0 < rawMenuMass D (D.originalMenu w.val) := by
  rw [rawMenuMass,← D.fiberMass_eq_original]
  exact (D.mem_reducedSupport _).mp w.property

theorem available (i : Incidence D.reducedSupport) :
    i.2.val.val ∈ D.originalMenu i.1.val :=
  Finset.mem_map.mpr ⟨i.2.val,i.2.property,rfl⟩

def conditionalRewards : RewardLaws (Incidence D.reducedSupport) where
  law i := mixture D R (D.originalMenu i.1.val) i.2.val.val
  probability i := mixture_probability D R (row_mass D i.1) (available D i)

theorem separate_moments {M₂ : ℝ} (hm : RewardMoments D R M₂) :
    RewardMoments (separate D.reducedTree) (conditionalRewards D R) M₂ :=
  ⟨fun _ => integrable_mixture D R hm.squareIntegrable _ _,
    fun i => integral_mixture_sq_le D R hm (row_mass D i.1) (available D i),
    fun i => mixture_incidence_mean D R hm i⟩

end CQL.MenuScores
