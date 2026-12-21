import SteklovActualCollarBulkSupport
import SteklovActualCollarEnergyRotation
import SteklovActualFrontierFinite
import SteklovConvexCellWitness

/-!
A true whole-body Rayleigh comparison for a fitted one-sided collar.
The three chart hypotheses concern actual sets of the original body:
inside its interior, top in its frontier, and no physical point above
that front in the chosen window. No supplied form or spectrum bound.
-/
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal ENNReal
namespace SharpSteklov

namespace DiameterAlignedBody

theorem actual_fitted_collar_trial_negative (K : DiameterAlignedBody) {l r h s η t : ℝ}
    (hlr : l ≤ r) (hh : 0 < h) (hη : 0 ≤ η) (hη' : η ≤ 1/2) (ht : 0 < t)
    {c : ℝ → ℝ} (hc : LipschitzWith η.toNNReal c)
    (hFit : actualCollarInterior l r h c ⊆
      (fun z => actualCollarFrame s z) '' interior K.carrier)
    (hTop : actualCollarTop l r h c ⊆
      (fun z => actualCollarFrame s z) '' frontier K.carrier)
    (hRoof : ∀ z ∈ (fun z => actualCollarFrame s z) '' interior K.carrier,
      euclideanX z ∈ Ioo l r → euclideanY z-c (euclideanX z) ≤ h)
    {u : PlanarTest} (hu : ContDiff ℝ 1 (fun p : ℝ × ℝ => u p.1 p.2))
    (hEnds : ∀ y, u l y=0 ∧ u r y=0) (hBottom : ∀ x, u x (-h)=0)
    (hFlat : flatCellBulk l r h u - (t/(1+4*η))*flatCellBoundaryTrace l r h u < 0) :
    K.actualSteklovProbeForm t (actualClampedCollarTrial l r h s c u) < 0 := by
  let R := actualCollarFrame s
  let w := actualUnrotatedCollarProbe l r h c u
  let D := R '' interior K.carrier
  let F := R '' frontier K.carrier
  let B := R '' K.carrier
  let μ := (Measure.hausdorffMeasure (X := Plane) 1)
  have hBg : IsCompact B := K.compact.image R.continuous
  have hDg : IsOpen D := R.toHomeomorph.isOpenMap _ isOpen_interior
  have hFront : frontier K.carrier ⊆ K.carrier := by
    intro z hz
    have H := frontier_subset_closure hz
    rwa [K.compact.isClosed.closure_eq] at H
  have hFg : IsCompact F := (K.compact.of_isClosed_subset isClosed_frontier hFront).image R.continuous
  have hMeas : MeasurableEmbedding R := R.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hPres : MeasurePreserving R μ μ := actualCollarFrame_arclength_preserving s
  have hFin : μ F < ∞ := by
    have h := hPres.measure_preimage_emb hMeas F
    change μ (R ⁻¹' (R '' frontier K.carrier)) = μ F at h
    rw [Set.preimage_image_eq _ R.injective] at h
    rw [← h]
    exact K.actual_frontier_hausdorff_measure_finite
  have hBFit : actualCollarInterior l r h c ⊆ B := hFit.trans (image_mono interior_subset)
  have hLocal := actual_clamped_collar_top_form_strict_negative hlr hh hη hη' ht hBg
    hc hBFit hu hEnds hBottom hFlat
  obtain ⟨L,hL⟩ := actual_clamped_collar_trial_globally_lipschitz (s := s) hlr hh.le hc.lipschitzOnWith hu
  have hW : LipschitzWith (L*1) w := by
    have hInv : LipschitzWith 1 R.symm := R.symm.isometry.lipschitz
    have hEq : (actualClampedCollarTrial l r h s c u) ∘ R.symm = w := by
      funext z
      simp only [Function.comp_apply,actualClampedCollarTrial,R,
        LinearIsometryEquiv.apply_symm_apply,actualUnrotatedCollarProbe,w]
    rw [← hEq]
    exact hL.comp hInv
  have hVolEq : actualEuclideanWeakEnergy (interior K.carrier) (w ∘ R) =
      actualEuclideanWeakEnergy D w := by
    have h := actual_clamped_frame_preserves_euclidean_bulk hW s D
    change actualEuclideanWeakEnergy (R ⁻¹' (R '' interior K.carrier)) (w ∘ R) =
      actualEuclideanWeakEnergy D w at h
    rwa [Set.preimage_image_eq _ R.injective] at h
  have hBulk := actual_unrotated_collar_bulk_supported_in_fitted_opening hlr hh.le
    hc.continuous hEnds hBottom hDg.measurableSet hFit hRoof
  have hFI : IntegrableOn (fun z => (w z)^2) F μ := by
    letI : IsFiniteMeasure (μ.restrict F) := ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
      exact hFin⟩
    have hCont : Continuous (fun z => (w z)^2) := hW.continuous.pow 2
    obtain ⟨M,hM⟩ := (hFg.image hCont).isBounded.exists_norm_le
    apply Integrable.of_bound hCont.aestronglyMeasurable M
    filter_upwards [ae_restrict_mem hFg.measurableSet] with z hz
    exact hM _ (mem_image_of_mem _ hz)
  have hTopLe : (∫ z in actualCollarTop l r h c, (w z)^2 ∂μ) ≤
      ∫ z in F, (w z)^2 ∂μ :=
    setIntegral_mono_set hFI (Filter.Eventually.of_forall fun z => sq_nonneg (w z))
      (Filter.Eventually.of_forall fun _ hz => hTop hz)
  have hTraceEq : (∫ z in F, (w z)^2 ∂μ) = K.actualBodyBoundaryMass (w ∘ R) :=
    hPres.setIntegral_image_emb hMeas (fun z => (w z)^2) (frontier K.carrier)
  unfold actualSteklovProbeForm
  change actualEuclideanWeakEnergy (interior K.carrier) (w ∘ R) -
    t*K.actualBodyBoundaryMass (w ∘ R) < 0
  rw [hVolEq]
  change actualEuclideanWeakEnergy D w - t*K.actualBodyBoundaryMass (w ∘ R) < 0
  rw [hBulk]
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (hTopLe.trans_eq hTraceEq) ht.le) _).trans_lt hLocal

#print axioms actual_fitted_collar_trial_negative
end DiameterAlignedBody
end SharpSteklov
