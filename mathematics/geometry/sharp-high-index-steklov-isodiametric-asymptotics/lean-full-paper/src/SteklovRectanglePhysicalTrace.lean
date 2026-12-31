import SteklovRectangleCartesian
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace SharpSteklov
open EndoConnected
set_option maxHeartbeats 3000000

theorem steklov_rect_vertical_isometry (e : ℝ) : Isometry (fun y : ℝ=>planeCart e y) := by
  apply Isometry.of_dist_eq
  intro x y
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [planeCart_dist_sq,Real.dist_eq,sub_self,zero_pow (by decide : (2:ℕ)≠0),zero_add,sq_abs]
theorem steklov_rect_horizontal_isometry (e : ℝ) : Isometry (fun x : ℝ=>planeCart x e) := by
  apply Isometry.of_dist_eq
  intro x y
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [planeCart_dist_sq,Real.dist_eq,sub_self,zero_pow (by decide : (2:ℕ)≠0),add_zero,sq_abs]

theorem steklov_line_restrict_map {F : ℝ→Plane} (hF : Isometry F) (l : ℝ) :
    (Measure.hausdorffMeasure (X:=Plane) 1).restrict (F '' Icc 0 l)=Measure.map F (volume.restrict (Icc 0 l)) := by
  ext t ht
  rw [Measure.restrict_apply ht,Measure.map_apply hF.continuous.measurable ht,
    Measure.restrict_apply (hF.continuous.measurable ht)]
  have h : t∩F '' Icc 0 l=F '' (F ⁻¹' t∩Icc 0 l) := by
    ext z;constructor
    · rintro ⟨hz,⟨x,hx,rfl⟩⟩; exact ⟨x,⟨hz,hx⟩,rfl⟩
    · rintro ⟨x,⟨hx,hs⟩,rfl⟩;exact ⟨hx,mem_image_of_mem _ hs⟩
  rw [h,hF.hausdorffMeasure_image (Or.inl zero_le_one),hausdorffMeasure_real]

theorem steklov_rect_frontier_cover {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    frontier (steklovPhysicalRect a b) ⊆
      ((fun y : ℝ=>planeCart 0 y) '' Icc 0 b ∪ (fun y : ℝ=>planeCart a y) '' Icc 0 b) ∪
      ((fun x : ℝ=>planeCart x 0) '' Icc 0 a ∪ (fun x : ℝ=>planeCart x b) '' Icc 0 a) := by
  unfold steklovPhysicalRect
  rw [←steklovCartesianHomeo.image_frontier,frontier_prod_eq,isClosed_Icc.closure_eq,isClosed_Icc.closure_eq,frontier_Icc,frontier_Icc]
  rintro z ⟨p,hp,rfl⟩
  rcases hp with h|h
  · rcases h with ⟨h1,h2⟩
    simp only [mem_insert_iff,mem_singleton_iff] at h2
    rcases h2 with e|e
    · exact Or.inr (Or.inl ⟨p.1,h1,by rw [steklov_cartesian_homeo_apply,e]⟩)
    · exact Or.inr (Or.inr ⟨p.1,h1,by rw [steklov_cartesian_homeo_apply,e]⟩)
  · rcases h with ⟨h1,h2⟩
    simp only [mem_insert_iff,mem_singleton_iff] at h1
    rcases h1 with e|e
    · exact Or.inl (Or.inl ⟨p.2,h2,by rw [steklov_cartesian_homeo_apply,e]⟩)
    · exact Or.inl (Or.inr ⟨p.2,h2,by rw [steklov_cartesian_homeo_apply,e]⟩)
  all_goals linarith

theorem steklov_rect_physical_trace_le {a b : ℝ} (ha : 0<a) (hb : 0<b) {f : Plane→ℝ} (hf : Continuous f) :
    steklovSmoothActualTrace (steklovPhysicalRect a b) f ≤
    ∫ z,(f ∘ steklovCartesianCLM) z ^2 ∂endoBoundaryVolume a b := by
  let μ := Measure.hausdorffMeasure (X:=Plane) 1
  let V (e : ℝ):=Measure.map (fun y : ℝ=>planeCart e y) (volume.restrict (Icc 0 b))
  let H (e : ℝ):=Measure.map (fun x : ℝ=>planeCart x e) (volume.restrict (Icc 0 a))
  have hμ : μ.restrict (frontier (steklovPhysicalRect a b))≤(V 0+V a)+(H 0+H b) := by
    have H0 := Measure.restrict_mono (steklov_rect_frontier_cover ha hb) (le_refl μ)
    have H1 := H0.trans ((Measure.restrict_union_le _ _).trans (add_le_add (Measure.restrict_union_le _ _) (Measure.restrict_union_le _ _)))
    rw [steklov_line_restrict_map (steklov_rect_vertical_isometry 0),steklov_line_restrict_map (steklov_rect_vertical_isometry a),
      steklov_line_restrict_map (steklov_rect_horizontal_isometry 0),steklov_line_restrict_map (steklov_rect_horizontal_isometry b)] at H1
    exact H1
  have hV (e : ℝ) : Integrable (fun z=>f z^2) (V e) := by
    unfold V
    rw [integrable_map_measure ((hf.pow 2).aestronglyMeasurable) ((steklov_rect_vertical_isometry e).continuous.aemeasurable)]
    exact ((hf.comp (steklov_rect_vertical_isometry e).continuous).pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hH (e : ℝ) : Integrable (fun z=>f z^2) (H e) := by
    unfold H
    rw [integrable_map_measure ((hf.pow 2).aestronglyMeasurable) ((steklov_rect_horizontal_isometry e).continuous.aemeasurable)]
    exact ((hf.comp (steklov_rect_horizontal_isometry e).continuous).pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hI:=integral_mono_measure hμ (ae_of_all _ (fun z=>sq_nonneg (f z))) ((hV 0).add_measure (hV a) |>.add_measure ((hH 0).add_measure (hH b)))
  rw [integral_add_measure ((hV 0).add_measure (hV a)) ((hH 0).add_measure (hH b)),
    integral_add_measure (hV 0) (hV a),integral_add_measure (hH 0) (hH b)] at hI
  have hIV (e : ℝ) : (∫ z,f z^2 ∂V e)=∫ y in Icc 0 b,f (planeCart e y)^2 :=
    integral_map (steklov_rect_vertical_isometry e).continuous.aemeasurable (hf.pow 2).aestronglyMeasurable
  have hIH (e : ℝ) : (∫ z,f z^2 ∂H e)=∫ x in Icc 0 a,f (planeCart x e)^2 :=
    integral_map (steklov_rect_horizontal_isometry e).continuous.aemeasurable (hf.pow 2).aestronglyMeasurable
  rw [hIV,hIV,hIH,hIH] at hI
  rw [endo_boundary_integral ((hf.comp steklovCartesianCLM.continuous).pow 2)]
  simp only [Function.comp_apply,steklov_cartesian_apply]
  unfold steklovSmoothActualTrace
  linarith only [hI]
#print axioms steklov_rect_physical_trace_le
end SharpSteklov
