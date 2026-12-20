import FermionicCompactness.PhysicalWeakCoordinateShifts
import FermionicReservoir.TensorTestUniqueness
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Genuine compact smooth tests are dense in physical real L²
This derives density from the already verified finite tensor box test
uniqueness theorem. A function orthogonal to compact smooth tests is
zero after the actual volume-exact Cartesian chart. No approximation
hypothesis, mollifier import, or Lebesgue differentiation is supplied.
-/
open MeasureTheory Filter Set Function
open scoped Topology ContDiff InnerProductSpace
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1050000

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

def actualSmoothTestSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (E → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const,HasCompactSupport.zero⟩
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f ∧ HasCompactSupport f at hf
    change ContDiff ℝ ∞ g ∧ HasCompactSupport g at hg
    change ContDiff ℝ ∞ (f+g) ∧ HasCompactSupport (f+g)
    exact ⟨hf.1.add hg.1,hf.2.add hg.2⟩
  smul_mem' := by
    intro c f hf
    change ContDiff ℝ ∞ f ∧ HasCompactSupport f at hf
    change ContDiff ℝ ∞ (c • f) ∧ HasCompactSupport (c • f)
    exact ⟨hf.1.const_smul c,HasCompactSupport.smul_left hf.2⟩

theorem actualSmoothTest_memLp (f : actualSmoothTestSpace E) : MemLp (f : E → ℝ) 2 μ :=
  (memLp_two_iff_integrable_sq f.property.1.continuous.aestronglyMeasurable).mpr
    ((f.property.1.continuous.pow 2).integrable_of_hasCompactSupport
      (by simpa only [pow_two] using f.property.2.mul_right))

noncomputable def actualSmoothTestEmbed : actualSmoothTestSpace E →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := (actualSmoothTest_memLp (μ := μ) f).toLp f
  map_add' f g := (actualSmoothTest_memLp (μ := μ) f).toLp_add (actualSmoothTest_memLp (μ := μ) g)
  map_smul' c f := (actualSmoothTest_memLp (μ := μ) f).toLp_const_smul c

theorem literal_compact_tests_dense_with_exact_chart
    {ι : Type*} [Fintype ι] (T : E ≃L[ℝ] (ι → ℝ))
    (hT : MeasurePreserving T μ (volume : Measure (ι → ℝ))) :
    DenseRange (actualSmoothTestEmbed (E := E) (μ := μ)) := by
  let J := actualSmoothTestEmbed (E := E) (μ := μ)
  let P := LinearMap.range J
  let Tm := T.toHomeomorph.toMeasurableEquiv
  have hTM : MeasurePreserving Tm μ (volume : Measure (ι → ℝ)) := hT
  have hInv := MeasurePreserving.symm Tm hTM
  have hO : Pᗮ = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro w hw
    let hm := (Lp.aestronglyMeasurable w).aemeasurable
    let u := hm.mk (w : E → ℝ)
    have hwu : (w : E → ℝ) =ᵐ[μ] u := hm.ae_eq_mk
    have huM : Measurable u := hm.measurable_mk
    have huL : MemLp u 2 μ := (Lp.memLp w).ae_eq hwu
    let U := u ∘ Tm.symm
    have hUM : Measurable U := huM.comp Tm.symm.measurable
    have hUL : MemLp U 2 volume := by
      exact (memLp_two_iff_integrable_sq hUM.aestronglyMeasurable).mpr
        (hInv.integrable_comp_of_integrable huL.integrable_sq)
    have hZero (a b : ι → ℝ) (k : ℕ) :
        (∫ z, smoothTensorBoxTest a b k z * U z) = 0 := by
      let φ := smoothTensorBoxTest a b k
      have hφC : ContDiff ℝ ∞ (φ ∘ T) := (smoothTensorBoxTest_contDiff a b k).comp T.contDiff
      have hφK : HasCompactSupport (φ ∘ T) := by
        have hK := smoothTensorBoxTest_hasCompactSupport a b k
        apply HasCompactSupport.of_support_subset_isCompact (hK.isCompact.image T.symm.continuous)
        intro X hX
        exact ⟨T X,subset_tsupport _ hX,T.symm_apply_apply X⟩
      let f : actualSmoothTestSpace E := ⟨φ ∘ T,hφC,hφK⟩
      have hPair := (P.mem_orthogonal w).mp hw (J f) (LinearMap.mem_range_self J f)
      have hInt : ⟪J f,w⟫_ℝ = ∫ X, (φ ∘ T) X*u X ∂μ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hwu,(actualSmoothTest_memLp (μ := μ) f).coeFn_toLp] with X hX hfX
        change (J f : E → ℝ) X = (φ ∘ T) X at hfX
        simp [RCLike.inner_apply,hX,hfX,mul_comm]
      have hBack (X : E) : Tm.symm (Tm X) = X := Tm.symm_apply_apply X
      have hMove : (∫ X, (φ ∘ T) X*u X ∂μ) = ∫ z, φ z*U z := by
        simpa only [U,Function.comp_apply,hBack] using hTM.integral_comp' (fun z => φ z*U z)
      rw [hInt,hMove] at hPair
      exact hPair
    have hU := ae_zero_of_locallyIntegrable_tensor_tests U hUM (hUL.locallyIntegrable (by norm_num)) hZero
    have hu : u =ᵐ[μ] 0 := by
      filter_upwards [hT.quasiMeasurePreserving.ae hU] with X hX
      change u (Tm.symm (T X)) = 0 at hX
      simpa only [show Tm.symm (T X) = X from T.symm_apply_apply X] using hX
    have hw₀ : w = 0 := by
      ext1
      filter_upwards [hwu,hu,Lp.coeFn_zero ℝ 2 μ] with X hX hZ hL
      simpa only [Pi.zero_apply,hX,hZ,hL]
    simpa only [Submodule.mem_bot] using hw₀
  have hClos : P.topologicalClosure = ⊤ := by
    rw [← P.orthogonal_orthogonal_eq_closure,hO,Submodule.bot_orthogonal_eq_top]
  apply dense_iff_closure_eq.mpr
  change closure ((P : Set (Lp ℝ 2 μ))) = Set.univ
  rw [← Submodule.topologicalClosure_coe,hClos,Submodule.top_coe]

end General

noncomputable def actualPhysicalCartesianCLE (d n : ℕ) :
    PhysicalConfig d n ≃L[ℝ] (PhysicalAxis d n → ℝ) :=
  ({ toEquiv := (cartesianConfiguration d n).toEquiv
     map_add' := by
       intro X Y
       funext p
       change (X+Y) p.1 p.2 = X p.1 p.2 + Y p.1 p.2
       simp only [Pi.add_apply,PiLp.add_apply]
     map_smul' := by
       intro c X
       funext p
       change (c • X) p.1 p.2 = c • X p.1 p.2
       simp only [Pi.smul_apply,PiLp.smul_apply] } :
    PhysicalConfig d n ≃ₗ[ℝ] (PhysicalAxis d n → ℝ)).toContinuousLinearEquiv

theorem literal_compact_tests_dense_configuration (d n : ℕ) :
    DenseRange (actualSmoothTestEmbed (E := PhysicalConfig d n) (μ := volume)) :=
  literal_compact_tests_dense_with_exact_chart (actualPhysicalCartesianCLE d n)
    (cartesianConfiguration_preserving d n)

theorem literal_compact_tests_dense_particle (d : ℕ) :
    DenseRange (actualSmoothTestEmbed (E := PhysicalPoint d) (μ := volume)) :=
  literal_compact_tests_dense_with_exact_chart (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d+1) => ℝ))
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin (d+1)))

end FermionicRecovery
