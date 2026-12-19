import GinibreEdgeMaxMarkFubini

open MeasureTheory Filter Set
open scoped ENNReal Topology Real
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 3500000

lemma edgeMark_integrable_compact_product (U V : Set ℝ)
    (hU : MeasurableSet U) (hV : MeasurableSet V) (hcU : IsCompact U) (hcV : IsCompact V)
    (hfinU : volume U < ∞) (hfinV : volume V < ∞)
    (a : ℝ) (K : ℝ → ℝ → ℂ) (hK : Continuous fun p : ℝ × ℝ => K p.1 p.2)
    (w : (ℝ × ℝ) → ℂ) (hw : Measurable w) (hb : ∀ p, ‖w p‖ ≤ 1) (k : ℕ) :
    Integrable (edgeMarkProductIntegrand a K w k)
      ((Measure.pi (fun _ : Fin k => volume.restrict V)).prod
        (Measure.pi (fun _ : Fin k => volume.restrict U))) := by
  let μ : Measure ℝ := volume.restrict U
  let ν : Measure ℝ := volume.restrict V
  letI : IsFiniteMeasure μ := ⟨by simpa [μ] using hfinU⟩
  letI : IsFiniteMeasure ν := ⟨by simpa [ν] using hfinV⟩
  let D (f : Fin k → ℝ) := (Matrix.of (fun i j => K (f i) (f j))).det
  have hD : Continuous D := by
    unfold D
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    exact hK.comp ((continuous_apply i).prodMk (continuous_apply j) :
      Continuous (fun f : Fin k → ℝ => (f i,f j)))
  have hM : Continuous (edgeMarkDensity a) := by unfold edgeMarkDensity; fun_prop
  let L (z : (Fin k → ℝ) × (Fin k → ℝ)) := (∏ i, ‖edgeMarkDensity a (z.2 i)‖)*‖D z.1‖
  have hL : Continuous L := by
    unfold L
    exact (continuous_finset_prod _ (fun i _ => (hM.norm.comp ((continuous_apply i).comp
      continuous_snd)))).mul (hD.norm.comp continuous_fst)
  let X := ((Set.univ : Set (Fin k)).pi (fun _ => V)) ×ˢ
    ((Set.univ : Set (Fin k)).pi (fun _ => U))
  have hCX : IsCompact X := (isCompact_univ_pi (fun _ => hcV)).prod (isCompact_univ_pi (fun _ => hcU))
  obtain ⟨C,hC⟩ := hCX.bddAbove_image hL.continuousOn
  have eMu : ∀ᵐ z ∂Measure.pi (fun _ : Fin k => μ), ∀ i, z i ∈ U := by
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => μ) i).ae (ae_restrict_mem hU)
  have eNu : ∀ᵐ z ∂Measure.pi (fun _ : Fin k => ν), ∀ i, z i ∈ V := by
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => ν) i).ae (ae_restrict_mem hV)
  have hm : Measurable (edgeMarkProductIntegrand a K w k) := by
    unfold edgeMarkProductIntegrand
    apply Measurable.mul _ (hD.measurable.comp measurable_fst)
    apply Finset.measurable_prod
    intro i _
    have hmi := (measurable_pi_apply i).comp (measurable_snd : Measurable (Prod.snd :
      (Fin k → ℝ) × (Fin k → ℝ) → Fin k → ℝ))
    have hmj := (measurable_pi_apply i).comp (measurable_fst : Measurable (Prod.fst :
      (Fin k → ℝ) × (Fin k → ℝ) → Fin k → ℝ))
    exact (hw.comp (hmi.prodMk hmj)).mul (hM.measurable.comp hmi)
  apply Integrable.of_bound hm.aestronglyMeasurable C
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae eNu,Measure.quasiMeasurePreserving_snd.ae eMu]
    with z hz₁ hz₂
  have hz : z ∈ X := ⟨fun i _ => hz₁ i,fun i _ => hz₂ i⟩
  refine le_trans ?_ (hC ⟨z,hz,rfl⟩)
  unfold edgeMarkProductIntegrand L D
  rw [norm_mul,norm_prod]
  refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => ?_))
    (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb _)

theorem edge_marked_weighted_fubini_box (U V : Set ℝ)
    (hU : MeasurableSet U) (hV : MeasurableSet V) (hcU : IsCompact U) (hcV : IsCompact V)
    (hfinU : volume U < ∞) (hfinV : volume V < ∞)
    (a : ℝ) (K : ℝ → ℝ → ℂ) (hK : Continuous fun p : ℝ × ℝ => K p.1 p.2)
    (w : (ℝ × ℝ) → ℂ) (hw : Measurable w) (hb : ∀ p, ‖w p‖ ≤ 1) :
    bulkFredholmSeries ((volume.restrict U).prod (volume.restrict V)) w
      (fun x y => edgeMarkedKernel K a x.1 x.2 y.1 y.2) =
      edgeUnmarkedWeightedFredholm (volume.restrict V) K
        (edgeFubiniMarkWeight (volume.restrict U) a w) :=
  edge_marked_weighted_fubini _ _ K a w (edgeMark_integrable_compact_product U V hU hV hcU hcV
    hfinU hfinV a K hK w hw hb)

lemma edge_marked_void_subbox_fubini (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (U s V : ℝ) (hSB : S ⊆ edgeStripWindow s U V)
    (a : ℝ) (K : ℝ → ℝ → ℂ) (hK : Continuous fun p : ℝ × ℝ => K p.1 p.2) :
    bulkFredholmSeries (bulkHalfPlane.restrict S) (fun _ => (-1:ℂ))
      (fun x y => edgeMarkedKernel K a x.1 x.2 y.1 y.2) =
      edgeUnmarkedWeightedFredholm (volume.restrict (Icc s V)) K
        (edgeFubiniMarkWeight (volume.restrict (Icc 0 U)) a (edgeVoidWeight S)) := by
  let B := edgeStripWindow s U V
  have hB : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  rw [←edge_void_on_restriction_eq_constant S hS]
  have he :
      bulkFredholmSeries (bulkHalfPlane.restrict S) (edgeVoidWeight S)
        (fun x y => edgeMarkedKernel K a x.1 x.2 y.1 y.2) =
      bulkFredholmSeries (bulkHalfPlane.restrict B) (edgeVoidWeight S)
        (fun x y => edgeMarkedKernel K a x.1 x.2 y.1 y.2) := by
    unfold bulkFredholmSeries bulkFredholmTerm
    apply tsum_congr
    intro k
    congr 1
    let T := Set.univ.pi (fun _ : Fin k => S)
    let G := fun f : Fin k → ℝ × ℝ => (∏ i, edgeVoidWeight S (f i)) *
        (Matrix.of (fun i j => edgeMarkedKernel K a (f i).1 (f i).2 (f j).1 (f j).2)).det
    have hT : MeasurableSet T := MeasurableSet.univ_pi (fun _ => hS)
    have hres : (Measure.pi (fun _ : Fin k => bulkHalfPlane.restrict B)).restrict T =
        Measure.pi (fun _ : Fin k => bulkHalfPlane.restrict S) := by
      rw [Measure.restrict_pi_pi]
      congr with i
      rw [Measure.restrict_restrict hS,inter_eq_left.mpr hSB]
    change (∫ f, G f ∂Measure.pi (fun _ : Fin k => bulkHalfPlane.restrict S)) = _
    rw [←hres,←integral_indicator hT]
    apply integral_congr_ae
    filter_upwards [] with f
    by_cases hf : f ∈ T
    · rw [Set.indicator_of_mem hf]
    · rw [Set.indicator_of_notMem hf]
      have h : ∃ i, f i ∉ S := by
        by_contra hx
        push_neg at hx
        exact hf (fun i _ => hx i)
      obtain ⟨i,hi⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _),zero_mul]
  rw [he]
  unfold B edgeStripWindow bulkHalfPlane
  rw [← Measure.prod_restrict]
  have hu : ((volume : Measure ℝ).restrict (Ioi 0)).restrict (Icc 0 U) =
      volume.restrict (Icc 0 U) := by
    rw [Measure.restrict_restrict measurableSet_Icc]
    apply Measure.restrict_congr_set
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hne] with x hx
    apply propext
    change (x ∈ Icc 0 U ∧ 0 < x) ↔ x ∈ Icc 0 U
    exact and_iff_left_of_imp (fun h => lt_of_le_of_ne h.1 (Ne.symm hx))
  rw [hu]
  exact edge_marked_weighted_fubini_box _ _ measurableSet_Icc measurableSet_Icc isCompact_Icc isCompact_Icc
    (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc]) a K hK _
    (edgeVoidWeight_measurable _ hS) (edgeVoidWeight_bound _)

#print axioms edge_marked_void_subbox_fubini
end
end GinibreWall
