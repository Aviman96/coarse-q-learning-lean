module

public import CQL.Equilibrium.CyclicTriangle
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The three mixing probabilities and their exact balance Jacobian -/

@[expose] public section
noncomputable section
namespace CQL.ValuationLimits
open CyclicTriangle Set
open scoped Matrix

abbrev Mix := Fin 3 → ℝ

def menu (i : Fin 3) : Menu support := ⟨{i,i+1},by revert i; decide⟩

def first (q : ChoiceProfile support) : Mix := fun i => q.val (menu i) i

theorem second (q : ChoiceProfile support) (i : Fin 3) :
    q.val (menu (i-1)) i = 1 - first q (i-1) := by
  have hm : (menu (i-1)).val = {i-1,i} := by fin_cases i <;> decide
  have hd : i-1 ≠ i := by fin_cases i <;> decide
  have he := q.sum_row (menu (i-1))
  rw [hm,Finset.sum_pair hd] at he
  exact eq_sub_of_add_eq' he

theorem frequencies (q : ChoiceProfile support) (i : Fin 3) :
    selectionMass tree q i = (first q i + (1 - first q (i-1))) / 3 ∧
    profileRewardMass tree q i = first q i / 3 := by
  have hm : menusFor support i = {menu i, menu (i-1)} := by fin_cases i <;> decide
  have hd : menu i ≠ menu (i-1) := by fin_cases i <;> decide
  have hp : payoff0 tree (menu i).val i = 1 := (tree_symmetric.2 i).2.1
  have hz : payoff0 tree (menu (i-1)).val i = 0 := by
    simpa only [menu,sub_add_cancel] using (tree_symmetric.2 (i-1)).2.2
  change (∑ m ∈ menusFor support i, (1/3:ℝ) * q.val m i) = _ ∧
    (∑ m ∈ menusFor support i, (1/3:ℝ) * q.val m i * payoff0 tree m.val i) = _
  have hs (f : Menu support → ℝ) :
      ∑ m ∈ menusFor support i, f m = f (menu i) + f (menu (i-1)) := by
    rw [hm,Finset.sum_pair hd]
  rw [hs,hs,hp,hz,second]
  change 1/3 * first q i + 1/3 * (1 - first q (i-1)) = _ ∧
    1/3 * first q i * 1 + 1/3 * (1 - first q (i-1)) * 0 = _
  constructor <;> ring

def mixingMatrix (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if j = i then (1-t)/3 else if j = i-1 then t/3 else 0

def balances (t : ℝ) (x : Mix) : Mix :=
  (mixingMatrix t).mulVec x - (fun _ => t/3)

theorem mixing_det (t : ℝ) :
    (mixingMatrix t).det = ((1-t)^3 + t^3)/27 := by
  rw [Matrix.det_fin_three]
  simp [mixingMatrix, show (0:Fin 3) - 1 = 2 by decide,
    show (2:Fin 3) - 1 = 1 by decide]
  ring

theorem det_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < (mixingMatrix t).det := by
  rw [mixing_det]
  have h := sub_pos.mpr ht.2
  have ht' := ht.1
  positivity

theorem balance_coord (t : ℝ) (x : Mix) (i : Fin 3) :
    balances t x i = ((1-t)*x i + t*x (i-1) - t) / 3 := by
  fin_cases i <;>
    simp [balances,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,mixingMatrix,
      show (0:Fin 3) - 1 = 2 by decide,show (2:Fin 3) - 1 = 1 by decide] <;> ring

theorem balance_exact (t : ℝ) (q : ChoiceProfile support) (i : Fin 3) :
    balances t (first q) i = profileRewardMass tree q i - t * selectionMass tree q i := by
  rw [balance_coord,(frequencies q i).1,(frequencies q i).2]
  ring

theorem regular_mixing {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (x : Mix) :
    0 < (fderiv ℝ (balances t) x).det := by
  let L := (mixingMatrix t).toLin'.toContinuousLinearMap
  have hd : HasFDerivAt (balances t) L x :=
    (L.hasFDerivAt (x := x)).sub_const (fun _ => t/3)
  rw [hd.fderiv]
  change 0 < LinearMap.det (mixingMatrix t).toLin'
  rw [LinearMap.det_toLin']
  exact det_pos ht

theorem unique_probabilities {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (q : ChoiceProfile support)
    (h : IsVE tree (fun _ => t) q) : first q = fun _ => t := by
  apply Matrix.mulVec_injective_of_det_ne_zero (det_pos ht).ne'
  have he : balances t (first q) = balances t (fun _ => t) := by
    funext i
    rw [balance_exact,balance_coord,← h.2 i]
    ring
  unfold balances at he
  exact sub_left_inj.mp he

theorem central_profile {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ q : ChoiceProfile support, IsVE tree (fun _ => t) q ∧
      ∀ i, q.val (menu i) i = t ∧ selectionMass tree q i = 1/3 ∧
        profileRewardMass tree q i / selectionMass tree q i = t := by
  obtain ⟨q,hq,_⟩ := fullyMixedDiagonalVE_of_symmetric tree_symmetric t ht
  have he := unique_probabilities ht q hq
  refine ⟨q,hq,fun i => ⟨congrFun he i,?_⟩⟩
  rw [(frequencies q i).1,(frequencies q i).2,he]
  constructor <;> ring

end CQL.ValuationLimits
