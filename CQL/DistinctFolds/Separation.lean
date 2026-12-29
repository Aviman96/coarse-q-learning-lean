module

public import CQL.DistinctFolds.Product
public import CQL.Equilibrium.Existence

/-!
# No simultaneous singularities of distinct components

A simultaneous pair would splice into a full equilibrium. At each
singular component the chosen residual displacement determines the
sensitivity displacement uniquely. An independent prescription of
zero and one for the same displacement would contradict surjectivity
of the full derivative. This argument also treats components having
many regular solutions.
-/

@[expose] public section
noncomputable section
namespace CQL.DistinctFolds
open Folds Critical BlockDeterminants Regularity
open scoped Matrix
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {T : ReducedTree S} {β : Sensitivity} {v : Valuation S}

structure Tests (T : ReducedTree S) : Prop where
  good : Good (equation T)
  minors : Nondegenerate T
  levels : GraphConnected T.support → DistinctLevels T

structure AllTests (T : ReducedTree S) : Prop extends Tests T where
  components : ∀ i, Tests (tree T i)

theorem Tests.simple (h : Tests T) (hv : IsSVE T β v) (hs : ¬ RegularAt T β v) :
    simple T β v :=
  h.good _ ((equation_iff T β v).mpr hv) (not_ne_iff.mp (mt (state_regular T β v).mp hs))

def restriction (i : Block H) : Valuation S →L[ℝ] Valuation (Nodes i) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => restrict H v i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def restrictionPlane (i : Block H) : Plane S →L[ℝ] Plane (Nodes i) :=
  ((restriction i).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (ContinuousLinearMap.snd ℝ _ _)

theorem equation_block (T : ReducedTree S) (i : Block T.support) (x : Plane S) :
    restriction i (equation T x) = equation (tree T i) (restrictionPlane i x) := by
  change restrict T.support (x.1 - assessment T 1 (x.2 • x.1)) i =
    restrict T.support x.1 i - assessment (blockTree T (rep i)) 1
      ((x.2 • x.1) ∘ Subtype.val)
  rw [block_assessment]
  rfl

theorem differential_block (T : ReducedTree S) (i : Block T.support) (x d : Plane S) :
    restriction i (fderiv ℝ (equation T) x d) =
      fderiv ℝ (equation (tree T i)) (restrictionPlane i x) (restrictionPlane i d) := by
  have he : restriction i ∘ equation T = equation (tree T i) ∘ restrictionPlane i :=
    funext (equation_block T i)
  have hl := (restriction i).hasFDerivAt.comp x
    (analytic_equation T x).differentiableAt.hasFDerivAt
  have hr := (analytic_equation (tree T i) (restrictionPlane i x)).differentiableAt.hasFDerivAt.comp
    x (restrictionPlane i).hasFDerivAt
  rw [he] at hl
  exact DFunLike.congr_fun (hl.unique hr) d

theorem AllTests.displacement (h : AllTests T) (hv : IsSVE T β v)
    (i : Block T.support) (hs : ¬ RegularAt (tree T i) β (restrict T.support v i))
    (d : Plane S) (t : ℝ)
    (he : restrict T.support (fderiv ℝ (equation T) (v,(β:ℝ)) d) i =
      t • column (tree T i) β (restrict T.support v i)) : d.2 = t := by
  have hr := (isSVE_iff T β v).mp hv i
  have hc := cofactors (h.components i).minors (connected_local _ _) hr hs
  obtain ⟨l,hl,hn⟩ := hc.left_exists hs
  have hj := (h.components i).simple hr hs
  have hw : fderiv ℝ (equation (tree T i)) (restrict T.support v i,(β:ℝ))
      (restrictionPlane i d) = t • column (tree T i) β (restrict T.support v i) :=
    (differential_block T i (v,(β:ℝ)) d).symm.trans he
  have eq := hl.pair (restrictionPlane i d)
  rw [hw,dotProduct_smul,smul_eq_mul] at eq
  exact mul_right_cancel₀ (hl.nonzero hj hn) eq.symm

theorem AllTests.unique_at (h : AllTests T) (hv : IsSVE T β v)
    {i j : Block T.support} (hi : ¬ RegularAt (tree T i) β (restrict T.support v i))
    (hj : ¬ RegularAt (tree T j) β (restrict T.support v j)) : i = j := by
  by_contra hn
  have hs : ¬ RegularAt T β v := fun hr => hi ((regularAt_iff T β v).mp hr i)
  let u (k : Block T.support) := (if k = j then (1:ℝ) else 0) •
    column (tree T k) β (restrict T.support v k)
  obtain ⟨d,hd⟩ := (h.toTests.simple hv hs).onto (assemble T.support u)
  have e (k) (hk : ¬ RegularAt (tree T k) β (restrict T.support v k)) :
      d.2 = if k = j then (1:ℝ) else 0 := by
    apply h.displacement hv k hk
    rw [hd,restrict_assemble]
  have hi' := e i hi
  have hj' := e j hj
  rw [ite_eq_right hn] at hi'
  rw [ite_eq_left rfl] at hj'
  exact zero_ne_one (hi'.symm.trans hj')

theorem singular_witness (hs : ¬ Regular T β) :
    ∃ v, IsSVE T β v ∧ ¬ RegularAt T β v := by
  simpa only [Regular,not_forall,exists_prop] using hs

theorem extend_two {i j : Block T.support} (hne : i ≠ j)
    {z : Valuation (Nodes i)} {w : Valuation (Nodes j)}
    (hz : IsSVE (tree T i) β z) (hw : IsSVE (tree T j) β w) :
    ∃ v, IsSVE T β v ∧ restrict T.support v i = z ∧ restrict T.support v j = w := by
  have hr (k : Block T.support) : ∃ a : ↥(sveSet (tree T k) β), True := by
    obtain ⟨a,ha⟩ := (sveSet_nonempty_isCompact (tree T k) β).1
    exact ⟨⟨a,ha⟩,trivial⟩
  let u : ∀ k, ↥(sveSet (tree T k) β) := fun k => Classical.choose (hr k)
  let b := Function.update (Function.update u j ⟨w,hw⟩) i ⟨z,hz⟩
  let v := assemble T.support (fun k => (b k).val)
  refine ⟨v,(isSVE_iff _ _ _).mpr ?_,?_,?_⟩
  · intro k
    unfold v
    rw [restrict_assemble]
    exact (b k).property
  · simp [v,b]
  · simp [v,b,hne.symm]

theorem AllTests.separate (h : AllTests T) {i j : Block T.support}
    (hi : ¬ Regular (tree T i) β) (hj : ¬ Regular (tree T j) β) : i = j := by
  obtain ⟨z,hz,hs⟩ := singular_witness hi
  obtain ⟨w,hw,ht⟩ := singular_witness hj
  by_contra hn
  obtain ⟨v,hv,he,hf⟩ := extend_two hn hz hw
  exact hn (h.unique_at hv (i := i) (j := j) (by rwa [he]) (by rwa [hf]))

theorem AllTests.critical_block (h : AllTests T) (hs : ¬ Regular T β) :
    ∃ i : Block T.support,
      (∃! z, IsSVE (tree T i) β z ∧ ¬ RegularAt (tree T i) β z) ∧
      ∀ j, j ≠ i → Regular (tree T j) β := by
  obtain ⟨v,hv,hn⟩ := singular_witness hs
  rw [regularAt_iff,not_forall] at hn
  obtain ⟨i,hi⟩ := hn
  have hz := (isSVE_iff T β v).mp hv i
  refine ⟨i,⟨_,⟨hz,hi⟩,fun w hw => ?_⟩,?_⟩
  · exact (h.components i).levels (connected_local _ _) β _ _ hw.1 hw.2 hz hi
  intro j hj
  by_contra hu
  exact hj (h.separate hu (fun hr => hi (hr _ hz)))

end CQL.DistinctFolds
