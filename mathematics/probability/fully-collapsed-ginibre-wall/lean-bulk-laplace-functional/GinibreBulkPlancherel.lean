import GinibreBulkSchwartzDense

open MeasureTheory Set Metric
open scoped ENNReal SchwartzMap FourierTransform ComplexConjugate InnerProductSpace

namespace GinibreWall

noncomputable def bulkSchwartzFourier : 𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.fourierTransformCLE ℂ

theorem bulkSchwartzFourier_inner (f g : 𝓢(ℝ, ℂ)) :
    ⟪bulkSchwartzLp (bulkSchwartzFourier f), bulkSchwartzLp (bulkSchwartzFourier g)⟫_ℂ =
      ⟪bulkSchwartzLp f, bulkSchwartzLp g⟫_ℂ := by
  have h (f g : 𝓢(ℝ, ℂ)) : ⟪bulkSchwartzLp f, bulkSchwartzLp g⟫_ℂ =
      ∫ x : ℝ, g x * conj (f x) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [SchwartzMap.coeFn_toLp f 2 volume, SchwartzMap.coeFn_toLp g 2 volume] with x hf hg
    change bulkSchwartzLp f x = _ at hf
    change bulkSchwartzLp g x = _ at hg
    rw [hf,hg]
    simp [RCLike.inner_apply]
  rw [h,h]
  exact bulk_schwartz_parseval g f

theorem bulkSchwartzFourier_norm (f : 𝓢(ℝ, ℂ)) :
    ‖bulkSchwartzLp (bulkSchwartzFourier f)‖ = ‖bulkSchwartzLp f‖ := by
  have h := congrArg Complex.re (bulkSchwartzFourier_inner f f)
  change RCLike.re ⟪bulkSchwartzLp (bulkSchwartzFourier f), bulkSchwartzLp (bulkSchwartzFourier f)⟫_ℂ =
     RCLike.re ⟪bulkSchwartzLp f, bulkSchwartzLp f⟫_ℂ at h
  simp only [← norm_sq_eq_re_inner (𝕜 := ℂ)] at h
  nlinarith [norm_nonneg (bulkSchwartzLp (bulkSchwartzFourier f)),
    norm_nonneg (bulkSchwartzLp f)]

noncomputable def bulkSchwartzRange : Submodule ℂ BulkL2 :=
  LinearMap.range bulkSchwartzLp.toLinearMap

noncomputable def bulkSchwartzRangeEquiv : 𝓢(ℝ, ℂ) ≃ₗ[ℂ] bulkSchwartzRange :=
  LinearEquiv.ofInjective bulkSchwartzLp.toLinearMap (SchwartzMap.injective_toLp 2 volume)

lemma bulkSchwartzRangeEquiv_val (f : 𝓢(ℝ, ℂ)) :
    (bulkSchwartzRangeEquiv f : BulkL2) = bulkSchwartzLp f := rfl

noncomputable def bulkFourierRange : bulkSchwartzRange →ₗᵢ[ℂ] BulkL2 where
  toLinearMap := bulkSchwartzLp.toLinearMap.comp
    (bulkSchwartzFourier.toLinearEquiv.toLinearMap.comp bulkSchwartzRangeEquiv.symm.toLinearMap)
  norm_map' z := by
    change ‖bulkSchwartzLp (bulkSchwartzFourier (bulkSchwartzRangeEquiv.symm z))‖ = ‖(z : BulkL2)‖
    rw [bulkSchwartzFourier_norm, ← bulkSchwartzRangeEquiv_val,
      bulkSchwartzRangeEquiv.apply_symm_apply]

noncomputable def bulkFourierInclusion : bulkSchwartzRange →L[ℂ] BulkL2 :=
  bulkSchwartzRange.subtypeL

lemma bulkFourierInclusion_dense : DenseRange bulkFourierInclusion := by
  intro x
  have hx := bulkSchwartzLp_denseRange x
  refine closure_mono (fun y hy => ?_) hx
  obtain ⟨z, rfl⟩ := hy
  exact ⟨bulkSchwartzRangeEquiv z, rfl⟩

noncomputable def bulkFourierL2 : BulkL2 →L[ℂ] BulkL2 :=
  bulkFourierRange.toContinuousLinearMap.extend bulkFourierInclusion
    bulkFourierInclusion_dense isometry_subtype_coe.isUniformInducing

lemma bulkFourierL2_schwartz (f : 𝓢(ℝ, ℂ)) :
    bulkFourierL2 (bulkSchwartzLp f) = bulkSchwartzLp (bulkSchwartzFourier f) := by
  change bulkFourierL2 (bulkFourierInclusion (bulkSchwartzRangeEquiv f)) = _
  rw [bulkFourierL2, ContinuousLinearMap.extend_eq]
  change bulkSchwartzLp (bulkSchwartzFourier (bulkSchwartzRangeEquiv.symm (bulkSchwartzRangeEquiv f))) = _
  rw [bulkSchwartzRangeEquiv.symm_apply_apply]

theorem bulkFourierL2_norm (f : BulkL2) : ‖bulkFourierL2 f‖ = ‖f‖ := by
  refine bulkSchwartzLp_denseRange.induction_on f
    (p := fun z => ‖bulkFourierL2 z‖ = ‖z‖)
    (isClosed_eq bulkFourierL2.continuous.norm continuous_norm) ?_
  intro g
  rw [bulkFourierL2_schwartz, bulkSchwartzFourier_norm]

noncomputable def bulkFourierL2Iso : BulkL2 →ₗᵢ[ℂ] BulkL2 :=
  ⟨bulkFourierL2.toLinearMap, bulkFourierL2_norm⟩

theorem bulkFourierL2_surjective : Function.Surjective bulkFourierL2 := by
  have hc : IsClosed (range bulkFourierL2) :=
    bulkFourierL2Iso.isometry.isUniformInducing.isComplete_range.isClosed
  have hsub : range bulkSchwartzLp ⊆ range bulkFourierL2 := by
    rintro y ⟨g, rfl⟩
    refine ⟨bulkSchwartzLp (bulkSchwartzFourier.symm g), ?_⟩
    rw [bulkFourierL2_schwartz, bulkSchwartzFourier.apply_symm_apply]
  intro f
  exact (closure_minimal hsub hc) (bulkSchwartzLp_denseRange f)

noncomputable def bulkFourierL2Unitary : BulkL2 ≃ₗᵢ[ℂ] BulkL2 :=
  LinearIsometryEquiv.ofSurjective bulkFourierL2Iso bulkFourierL2_surjective

#print axioms bulkFourierL2Unitary

end GinibreWall
