module

public import CQL.Folds.PayoffTransfer

/-!
# Measurability of separation on all fibers

A nonzero distance is witnessed by an extra real coordinate.
The two singular tests, equality of sensitivities, and the witness
identity are closed conditions. Compact exhaustion is therefore
enough, without any bound on the number of folds.
-/

@[expose] public section
noncomputable section
namespace CQL.Critical
open CQL.Folds Set Filter MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} {i j : S}
open Metric

def Separated (g : Assessment S) : Prop :=
  ∀ x y, g x = 0 → stateDet g x = 0 → g y = 0 → stateDet g y = 0 → x.2 = y.2 → x = y

def separatedSet (H : MenuSupport S) :=
  {p : Parameters H | Separated (equation ⟨H,p⟩)}

abbrev PairTest (S : Type*) := Plane S × Plane S × ℝ

theorem separated_isGδ (H : MenuSupport S) : IsGδ (separatedSet H) := by
  let R (p : Parameters H) := equation ⟨H,p⟩
  let Z := {z : Parameters H × PairTest S |
    R z.1 z.2.1 = 0 ∧ stateDet (R z.1) z.2.1 = 0 ∧
    R z.1 z.2.2.1 = 0 ∧ stateDet (R z.1) z.2.2.1 = 0 ∧
    z.2.1.2 = z.2.2.1.2 ∧ dist z.2.1 z.2.2.1 * z.2.2.2 = 1}
  have closed : IsClosed Z := by
    have hu : Continuous (fun z : Parameters H × PairTest S => z.2.1) :=
      continuous_fst.comp continuous_snd
    have hv : Continuous (fun z : Parameters H × PairTest S => z.2.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have h₁ := (test_continuous (H := H)).comp (continuous_fst.prodMk hu)
    have h₂ := (test_continuous (H := H)).comp (continuous_fst.prodMk hv)
    simp only [Z,Set.ofPred_and]
    exact (isClosed_eq h₁.fst continuous_const).inter
      ((isClosed_eq h₁.snd.fst continuous_const).inter
        ((isClosed_eq h₂.fst continuous_const).inter
          ((isClosed_eq h₂.snd.fst continuous_const).inter
            ((isClosed_eq hu.snd hv.snd).inter
              (isClosed_eq ((hu.dist hv).mul (continuous_snd.comp
                (continuous_snd.comp continuous_snd))) continuous_const)))))
  let C (n : ℕ) := {z : Parameters H × ↥(closedBall (0 : PairTest S) n) | (z.1,z.2.val) ∈ Z}
  have hc (n : ℕ) : IsClosed (Prod.fst '' C n) := by
    let _ := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : PairTest S) (n : ℝ))
    apply isClosedMap_fst_of_compactSpace
    exact closed.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have eq : separatedSet H = ⋂ n : ℕ, (Prod.fst '' C n)ᶜ := by
    ext p
    rw [separatedSet,Set.mem_ofPred_eq,mem_iInter]
    constructor
    · rintro hr n ⟨⟨q,⟨⟨x,y,t⟩,_⟩⟩,⟨hx,hd,hy,hd',hb,ht⟩,rfl⟩
      have he : x = y := hr x y hx hd hy hd' hb
      change dist x y * t = 1 at ht
      simp [he] at ht
    · intro hg x y hx hd hy hd' hb
      by_contra hn
      let z : PairTest S := (x,y,(dist x y)⁻¹)
      obtain ⟨n,h⟩ := exists_nat_gt ‖z‖
      have hm : z ∈ closedBall (0 : PairTest S) (n : ℝ) := mem_closedBall_zero_iff.mpr h.le
      exact hg n ⟨⟨p,⟨z,hm⟩⟩,⟨hx,hd,hy,hd',hb,mul_inv_cancel₀ (dist_ne_zero.mpr hn)⟩,rfl⟩
  rw [eq]
  exact IsGδ.iInter_of_isOpen fun n => (hc n).isOpen_compl

end CQL.Critical
