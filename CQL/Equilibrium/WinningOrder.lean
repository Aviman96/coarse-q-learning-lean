module

public import CQL.Equilibrium.WinnerComparison

/-!
# Generic ordering of winning classes on each fixed support

December B.8. Relative closedness and affine nullity hold for each
pair of distinct winners of each pure menu selector, simultaneously
for every compatible VE. Zero-dimensional probability charts, unused
classes, and noncompeting winners are all allowed.
-/

@[expose] public section
noncomputable section
namespace CQL.WinnerOrder
open MeasureTheory Set Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
variable (a : Selector H) (i j : S)

def tie : Set (Parameters H) := {p | comparison a p.mass i j p.payoff = 0}

theorem tie_closed : IsClosed (tie a i j) := by
  have hc := (parametersHomeomorphProd H).continuous
  have hm (ω : Menu H) : Continuous (fun p : Parameters H => p.mass ω) :=
    (continuous_apply ω).comp (continuous_subtype_val.comp (continuous_fst.comp hc))
  have hr (k : S) : Continuous (fun p : Parameters H => reward a p.mass k p.payoff) := by
    simp only [reward_apply]
    exact continuous_finsetSum _ fun ω _ => ((hm ω).mul continuous_const).mul
      ((continuous_apply (⟨ω,a ω⟩ : Incidence H)).comp (continuous_snd.comp hc))
  have hn (k : S) : Continuous (fun p : Parameters H => mass a p.mass k) :=
    continuous_finsetSum _ fun ω _ => (hm ω).mul continuous_const
  exact isClosed_eq (((hn j).mul (hr i)).sub ((hn i).mul (hr j))) continuous_const

theorem tie_null (hi : i ∈ WinningClasses a) (hj : j ∈ WinningClasses a) (hij : i ≠ j) :
    ParameterNull (tie a i j) := by
  classical
  let : MeasurableSpace (Parameters H) := borel (Parameters H)
  let : BorelSpace (Parameters H) := ⟨rfl⟩
  let base := H.nonempty_menu.some
  have em : IsOpenEmbedding (parameterCoordinates base) :=
    (isOpen_parameterChartDomain H).isOpenEmbedding_subtypeVal.comp (parameterChart base).isOpenEmbedding
  refine ⟨base,?_⟩
  rw [Measure.volume_eq_prod]
  refine Measure.measure_prod_null_of_ae_null
    (em.measurableEmbedding.measurableSet_image' (tie_closed a i j).measurableSet) (.of_forall ?_)
  intro x
  let E := Prod.mk x ⁻¹' (parameterCoordinates base '' tie a i j)
  rcases E.eq_empty_or_nonempty with h | ⟨π,p,_,he⟩
  · change volume E = 0
    rw [h,measure_empty]
  · have hp : simplexCoordinates base p.mass = x := congrArg Prod.fst he
    apply measure_mono_null _ (comparison_null a p.mass hi hj hij p.mass_pos)
    rintro u ⟨q,hq,eq⟩
    have hu : q.payoff = u := congrArg Prod.snd eq
    have hx : simplexCoordinates base q.mass = x := congrArg Prod.fst eq
    have hm : p.mass = q.mass := by
      rw [← restore_simplexCoordinates base _ p.sum_mass,
        ← restore_simplexCoordinates base _ q.sum_mass,hp,hx]
    change comparison a p.mass i j u = 0
    rw [hm,← hu]
    exact hq

def Orders (p : Parameters H) : Prop :=
  ∀ v, v ∈ veSet ⟨H,p⟩ → ∀ a : Selector H, IsStrictSelector H v a → InjOn v (WinningClasses a)

theorem stratum (H : MenuSupport S) :
    ∃ good : Set (Parameters H), IsOpen good ∧ Dense good ∧ ParameterNull goodᶜ ∧
      ∀ p ∈ good, Orders p := by
  classical
  let W := {w : Selector H × S × S //
    w.2.1 ∈ WinningClasses w.1 ∧ w.2.2 ∈ WinningClasses w.1 ∧ w.2.1 ≠ w.2.2}
  let bad (w : W) := tie w.val.1 w.val.2.1 w.val.2.2
  have hc : IsClosed (⋃ w, bad w) := isClosed_iUnion_of_finite fun w => tie_closed _ _ _
  let base := H.nonempty_menu.some
  have hn : ParameterNull (⋃ w, bad w) := by
    refine (parameterNull_iff base _).mpr ?_
    rw [Set.image_iUnion]
    exact measure_iUnion_null fun w => (parameterNull_iff base _).mp
      (tie_null _ _ _ w.property.1 w.property.2.1 w.property.2.2)
  have he : interior (⋃ w, bad w) = ∅ := by
    have ho : IsOpenMap (parameterCoordinates base) :=
      ((isOpen_parameterChartDomain H).isOpenEmbedding_subtypeVal.comp
        (parameterChart base).isOpenEmbedding).isOpenMap
    apply Set.not_nonempty_iff_eq_empty.mp
    intro hne
    have hpos := (ho _ isOpen_interior).measure_pos (μ := volume) (hne.image (parameterCoordinates base))
    exact hpos.ne' (measure_mono_null (image_mono interior_subset) ((parameterNull_iff base _).mp hn))
  refine ⟨_,hc.isOpen_compl,interior_eq_empty_iff_dense_compl.mp he,by rwa [compl_compl],?_⟩
  intro p hp v hv a ha i hi j hj eq
  by_contra hij
  exact hp (mem_iUnion.mpr ⟨⟨⟨a,i,j⟩,hi,hj,hij⟩,tied a p ha hv eq⟩)

/-- The hypothesis in December B.8 is only strictness within each menu. -/
theorem generic_ordering (H : MenuSupport S) :
    Generically (fun p : Parameters H => ∀ v, MenuWiseStrict H v → v ∈ veSet ⟨H,p⟩ →
      ∀ a : Selector H, IsStrictSelector H v a → InjOn v (WinningClasses a)) := by
  obtain ⟨good,ho,hd,hn,hg⟩ := stratum H
  exact ⟨good,residual_of_dense_open ho hd,hn,fun p hp v _ hv => hg p hp v hv⟩

/-- On this stratum the historical stronger strict-VE predicate agrees with
the December condition on menu-wise strict valuation equilibria. -/
theorem generic_strict_iff (H : MenuSupport S) :
    Generically (fun p : Parameters H => ∀ v, IsStrictVE ⟨H,p⟩ v ↔
      v ∈ veSet ⟨H,p⟩ ∧ MenuWiseStrict H v) := by
  obtain ⟨good,ho,hd,hn,hg⟩ := stratum H
  refine ⟨good,residual_of_dense_open ho hd,hn,?_⟩
  intro p hp v
  rw [isStrictVE_iff,menuWiseStrict_iff_exists_strictSelector]
  exact ⟨fun ⟨hv,a,ha,_⟩ => ⟨hv,a,ha⟩,fun ⟨hv,a,ha⟩ => ⟨hv,a,ha,hg p hp v hv a ha⟩⟩

end CQL.WinnerOrder
