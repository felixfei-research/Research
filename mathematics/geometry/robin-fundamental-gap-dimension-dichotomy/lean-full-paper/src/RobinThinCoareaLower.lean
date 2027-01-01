import RobinThinProjectedCoarea
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 900000
theorem tail_embed_opNorm_le (d : ℕ) : ‖tailEmbed d‖≤1 := by
  apply (tailEmbed d).opNorm_le_bound (by norm_num)
  intro y
  simp [tail_embed_norm]
theorem projected_radial_weight_le {dim m : ℕ} [Nontrivial (Point dim)]
    (K : Region dim) (hc : (0:Point dim)∈K.carrier) (T : Point m→L[ℝ]Point dim) (hT : ‖T‖≤1) (θ : Sphere dim) :
    0≤projectedRadialWeight K T θ ∧ projectedRadialWeight K T θ≤radialSurfaceWeight K 0 θ := by
  refine ⟨mul_nonneg (pow_nonneg (radial_radius_pos K hc θ).le _) (norm_nonneg _),?_⟩
  unfold projectedRadialWeight radialSurfaceWeight
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (radial_radius_pos K hc θ).le _)
  exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hT)
theorem projected_radial_integrable {dim m : ℕ} [Nontrivial (Point dim)]
    (K : Region dim) (hc : (0:Point dim)∈K.carrier) (T : Point m→L[ℝ]Point dim) (hT : ‖T‖≤1)
    {F : Point dim→ℝ} (hF : Continuous F) :
    Integrable (fun θ : Sphere dim=>projectedRadialWeight K T θ*F (radialRadius K 0 θ•θ.val)) (sphereMeasure dim) := by
  obtain ⟨C,hC,hBound⟩:=radial_surface_weight_bounds K hc
  have hf : Continuous (fun θ : Sphere dim=>F (radialRadius K 0 θ•θ.val)) :=
    hF.comp ((radial_radius_continuous K hc).smul continuous_subtype_val)
  obtain ⟨B,hB⟩:=(isCompact_univ.image hf).isBounded.exists_norm_le
  have hm : Measurable (projectedRadialWeight K T) := by
    apply ((radial_radius_continuous K hc).measurable.pow_const dim).mul
    exact measurable_norm.comp (((ContinuousLinearMap.compL ℝ (Point m) (Point dim) ℝ).flip T).continuous.measurable.comp
      ((measurable_fderiv ℝ (radialGauge K 0)).comp measurable_subtype_coe))
  apply Integrable.of_bound (hm.mul hf.measurable).aestronglyMeasurable (C*max B 0)
  filter_upwards with θ
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (projected_radial_weight_le K hc T hT θ).1]
  exact mul_le_mul ((projected_radial_weight_le K hc T hT θ).2.trans (hBound θ).2)
    ((hB _ (mem_image_of_mem _ (mem_univ θ))).trans (le_max_left _ _)) (norm_nonneg _) hC
theorem radial_weighted_integrable {dim : ℕ} [Nontrivial (Point dim)]
    (K : Region dim) (hc : (0:Point dim)∈K.carrier) {F : Point dim→ℝ} (hF : Continuous F) :
    Integrable (fun θ : Sphere dim=>radialSurfaceWeight K 0 θ*F (radialRadius K 0 θ•θ.val)) (sphereMeasure dim) := by
  obtain ⟨C,hC,hBound⟩:=radial_surface_weight_bounds K hc
  have hf : Continuous (fun θ : Sphere dim=>F (radialRadius K 0 θ•θ.val)) :=
    hF.comp ((radial_radius_continuous K hc).smul continuous_subtype_val)
  obtain ⟨B,hB⟩:=(isCompact_univ.image hf).isBounded.exists_norm_le
  apply Integrable.of_bound ((radial_surface_weight_measurable K hc).mul hf.measurable).aestronglyMeasurable (C*max B 0)
  filter_upwards with θ
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hBound θ).1]
  exact mul_le_mul (hBound θ).2 ((hB _ (mem_image_of_mem _ (mem_univ θ))).trans (le_max_left _ _)) (norm_nonneg _) hC
theorem thin_coarea_surface_lower (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    {F : Point (k+3)→ℝ} (hF : Continuous F) (hF0 : ∀ z,0≤F z) :
    (∫ x,thinSliceSurfaceReadout k D ε hD hε F x)≤∫ z,F z ∂surfaceMeasure (thinPhysicalCentered k D ε hD hε) := by
  let K:=thinPhysicalRegion k D ε hD hε
  let hc:=thin_physical_origin k hD hε
  rw [←thin_projected_coarea k hD hε hF,radial_surface_real_integral _ F hF.measurable]
  change (∫ θ : Sphere (k+3),projectedRadialWeight K (tailEmbed (k+1)) θ*F (radialRadius K 0 θ•θ.val) ∂sphereMeasure (k+3))≤
    ∫ θ : Sphere (k+3),radialSurfaceWeight K 0 θ*F (radialBoundary K 0 θ) ∂sphereMeasure (k+3)
  simp only [radialBoundary,zero_add]
  apply integral_mono_ae (projected_radial_integrable K hc _ (tail_embed_opNorm_le _) hF) (radial_weighted_integrable K hc hF)
  exact ae_of_all _ fun θ=>mul_le_mul_of_nonneg_right (projected_radial_weight_le K hc _ (tail_embed_opNorm_le _) θ).2 (hF0 _)
#print axioms tail_embed_opNorm_le
#print axioms projected_radial_weight_le
#print axioms projected_radial_integrable
#print axioms radial_weighted_integrable
#print axioms thin_coarea_surface_lower
end RobinFull
