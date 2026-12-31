import SteklovRadialGauge
import Mathlib.MeasureTheory.Measure.Hausdorff

noncomputable section
open Set Metric MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace SharpSteklov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem steklov_chart_lipschitz {K : Set E} (hK : Convex ℝ K) (hC : IsCompact K)
    {c : E} (hc : c ∈ interior K) (v : ℝ→E) {I : Set ℝ} {L : ℝ≥0}
    (hI : IsCompact I) (hN : I.Nonempty) (hv : LipschitzOnWith L v I)
    (hV : ∀ t∈I,v t≠0) :
    ∃ C : ℝ≥0,LipschitzOnWith C (steklovChart K c v) I := by
  obtain ⟨D,hD⟩ := steklov_radius_lipschitz hK hC hc v hI hN hv hV
  obtain ⟨m,M,hm,hr⟩ := steklov_radius_pos_bounds hK hC hc v hI hN hv.continuousOn hV
  obtain ⟨B,hB⟩ := (hI.image_of_continuousOn hv.continuousOn).isBounded.exists_norm_le
  obtain ⟨t,ht⟩ := hN
  have hM : 0≤M := hm.le.trans ((hr t ht).1.trans (hr t ht).2)
  have hB0 : 0≤B := (norm_nonneg _).trans (hB _ (mem_image_of_mem _ ht))
  let C := ((M*(L:ℝ)+(D:ℝ)*B)).toNNReal
  refine ⟨C,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  let r := steklovRadius K c v
  have hRx : 0≤r x := hm.le.trans (hr x hx).1
  have H : steklovChart K c v x-steklovChart K c v y =
      r x • (v x-v y)+(r x-r y) • v y := by
    unfold steklovChart r
    simp only [smul_sub,sub_smul]
    abel
  rw [dist_eq_norm,H]
  calc
    _ ≤ ‖r x • (v x-v y)‖+‖(r x-r y) • v y‖ := norm_add_le _ _
    _ = r x*dist (v x) (v y)+dist (r x) (r y)*‖v y‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hRx,dist_eq_norm,Real.dist_eq]
      rfl
    _ ≤ M*((L:ℝ)*dist x y)+((D:ℝ)*dist x y)*B := by
      gcongr
      · exact (hr x hx).2
      · exact hv.dist_le_mul x hx y hy
      · exact hD.dist_le_mul x hx y hy
      · exact hB _ (mem_image_of_mem _ hy)
    _ = (C:ℝ)*dist x y := by
      dsimp [C]
      rw [max_eq_left (by positivity)]
      ring

/-- Actual Hausdorff-one measure on the Euclidean chart image is
dominated by the pushforward of interval volume. This is a measure
upper bound, not a replacement definition of boundary arclength. -/
theorem steklov_chart_measure_dom [MeasurableSpace E] [BorelSpace E] {γ : ℝ→E} {I : Set ℝ} {C : ℝ≥0}
    (hI : IsCompact I) (hL : LipschitzOnWith C γ I) :
    (Measure.hausdorffMeasure (X:=E) 1).restrict (γ '' I) ≤
      (C:ℝ≥0∞) • Measure.map γ (volume.restrict I) := by
  have hγ : ContinuousOn γ I := hL.continuousOn
  have hImg : IsCompact (γ '' I) := hI.image_of_continuousOn hγ
  have hMeas : AEMeasurable γ (volume.restrict I) :=
    hγ.aemeasurable hI.measurableSet
  apply Measure.le_iff.2
  intro s hs
  rw [Measure.restrict_apply hs,Measure.smul_apply,Measure.map_apply_of_aemeasurable hMeas hs]
  have he : s∩γ '' I = γ '' (γ ⁻¹' s∩I) := by
    ext y
    constructor
    · rintro ⟨hs,⟨x,hx,rfl⟩⟩
      exact ⟨x,⟨hs,hx⟩,rfl⟩
    · rintro ⟨x,⟨hs,hx⟩,rfl⟩
      exact ⟨hs,⟨x,hx,rfl⟩⟩
  have h := (hL.mono (inter_subset_right : γ ⁻¹' s∩I ⊆ I)).hausdorffMeasure_image_le
    (d:=(1:ℝ)) zero_le_one
  rw [← he,ENNReal.rpow_one,hausdorffMeasure_real] at h
  rw [Measure.restrict_apply₀' hI.measurableSet.nullMeasurableSet]
  exact h
#print axioms steklov_chart_lipschitz
#print axioms steklov_chart_measure_dom
end SharpSteklov
