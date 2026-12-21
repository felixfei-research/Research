import SteklovActualClampedLocalForm
import SteklovConvexCellMeasure

/-!
Actual restriction of the whole physical volume form to an open one-sided
collar in straightened coordinates. The two cut lines and the two graph
seams are Lebesgue-null in the actual Euclidean plane. Outside the fitted
opening the global weak-H¹ probe is locally zero, not merely zero in a
model quadratic form.
-/
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology Interval NNReal ENNReal
namespace SharpSteklov

private theorem actual_plane_ae_not_graph {f : ℝ → ℝ} (hf : Measurable f) :
    ∀ᵐ z ∂(volume : Measure Plane), euclideanY z ≠ f (euclideanX z) := by
  have hM : MeasurableSet {p : ℝ × ℝ | p.2 ≠ f p.1} :=
    (measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)).compl
  have hP : ∀ᵐ p ∂((volume : Measure ℝ).prod volume), p.2 ≠ f p.1 := by
    apply (Measure.ae_prod_iff_ae_ae hM).2
    exact Filter.Eventually.of_forall fun x => by
      apply ae_iff.mpr
      have e : {y : ℝ | ¬ y ≠ f x} = {f x} := by ext y; simp
      rw [e,measure_singleton]
  simpa only [euclideanCoordinates_fst,euclideanCoordinates_snd] using
    euclideanCoordinates_volumePreserving.quasiMeasurePreserving.ae hP

private theorem actual_unrotated_collar_probe_zero_if_left {l r h : ℝ} (hlr : l ≤ r)
    {c : ℝ → ℝ} {u : PlanarTest} (hEnd : ∀ y, u l y=0 ∧ u r y=0) {z : Plane}
    (hx : euclideanX z ≤ l) : actualUnrotatedCollarProbe l r h c u z=0 := by
  simp only [actualUnrotatedCollarProbe,collarReferencePoint,collarClamp_eq_left hlr hx]
  exact (hEnd _).1

private theorem actual_unrotated_collar_probe_zero_if_right {l r h : ℝ}
    {c : ℝ → ℝ} {u : PlanarTest} (hEnd : ∀ y, u l y=0 ∧ u r y=0) {z : Plane}
    (hx : r ≤ euclideanX z) : actualUnrotatedCollarProbe l r h c u z=0 := by
  simp only [actualUnrotatedCollarProbe,collarReferencePoint,collarClamp_eq_right hx]
  exact (hEnd _).2

private theorem actual_unrotated_collar_probe_zero_if_below {l r h : ℝ} (hh : 0 ≤ h)
    {c : ℝ → ℝ} {u : PlanarTest} (hBottom : ∀ x, u x (-h)=0) {z : Plane}
    (hx : euclideanX z ∈ Icc l r) (hy : euclideanY z-c (euclideanX z) ≤ -h) :
    actualUnrotatedCollarProbe l r h c u z=0 := by
  simp only [actualUnrotatedCollarProbe,collarReferencePoint,collarClamp_eq_of_mem hx,
    collarClamp_eq_left (neg_le_self hh) hy,hBottom]

theorem actual_unrotated_collar_bulk_supported_in_fitted_opening {l r h : ℝ}
    (hlr : l ≤ r) (hh : 0 ≤ h) {c : ℝ → ℝ} (hc : Continuous c) {u : PlanarTest}
    (hEnds : ∀ y, u l y=0 ∧ u r y=0) (hBottom : ∀ x, u x (-h)=0)
    {S : Set Plane} (hS : MeasurableSet S) (hFit : actualCollarInterior l r h c ⊆ S)
    (hRoof : ∀ z ∈ S, euclideanX z ∈ Ioo l r → euclideanY z-c (euclideanX z) ≤ h) :
    actualEuclideanWeakEnergy S (actualUnrotatedCollarProbe l r h c u) =
      actualEuclideanWeakEnergy (actualCollarInterior l r h c) (actualUnrotatedCollarProbe l r h c u) := by
  let D := actualCollarInterior l r h c
  let v := actualUnrotatedCollarProbe l r h c u
  let G (z : Plane) :=
    (lineDeriv ℝ v z (EuclideanSpace.single (0 : Fin 2) (1:ℝ)))^2 +
    (lineDeriv ℝ v z (EuclideanSpace.single (1 : Fin 2) (1:ℝ)))^2
  have hO : IsOpen D := actualCollarInterior_isOpen hc
  have hRegular : Continuous (fun z : Plane => euclideanY z-c (euclideanX z)) :=
    euclideanY_lipschitz.continuous.sub (hc.comp euclideanX_lipschitz.continuous)
  have hN (a : ℝ) : ∀ᵐ z ∂(volume : Measure Plane), euclideanY z-c (euclideanX z) ≠ a := by
    have hm : Measurable (fun x => c x+a) := (hc.add continuous_const).measurable
    filter_upwards [actual_plane_ae_not_graph hm] with z hz
    exact fun h => hz (by linarith only [h])
  change (∫ z in S, G z) = ∫ z in D, G z
  rw [← Measure.restrict_restrict_of_subset hFit,← integral_indicator hO.measurableSet]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (DiameterAlignedBody.euclidean_ae_not_vertical l),
    ae_restrict_of_ae (DiameterAlignedBody.euclidean_ae_not_vertical r),ae_restrict_of_ae (hN (-h)),
    ae_restrict_of_ae (hN h),ae_restrict_mem hS] with z hzL hzR hzBot hzTop hzS
  by_cases hz : z ∈ D
  · rw [indicator_of_mem hz]
  · rw [indicator_of_notMem hz]
    have hZero {T : Set Plane} (hTO : IsOpen T) (hzT : z∈T)
        (hV : ∀ t∈T, v t=0) : G z=0 := by
      have hA : v =ᶠ[𝓝 z] (fun _ => (0:ℝ)) := by
        have hNear : ∀ᶠ w in 𝓝 z, w ∈ T := hTO.mem_nhds hzT
        filter_upwards [hNear] with w hw
        exact hV w hw
      have h0 (d : Plane) : lineDeriv ℝ v z d = 0 := by
        rw [hA.lineDeriv_eq]
        simp [lineDeriv]
      simp only [G,h0,zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero]
    by_cases hL : euclideanX z < l
    · exact hZero (isOpen_Iio.preimage euclideanX_lipschitz.continuous) hL
        (fun w hw => actual_unrotated_collar_probe_zero_if_left hlr hEnds
          (show euclideanX w < l from hw).le)
    · by_cases hR : r < euclideanX z
      · exact hZero (isOpen_Ioi.preimage euclideanX_lipschitz.continuous) hR
          (fun w hw => actual_unrotated_collar_probe_zero_if_right hEnds
            (show r < euclideanX w from hw).le)
      · have hx : euclideanX z ∈ Ioo l r :=
          ⟨lt_of_le_of_ne (le_of_not_gt hL) hzL.symm,lt_of_le_of_ne (le_of_not_gt hR) hzR⟩
        by_cases hDown : euclideanY z-c (euclideanX z) < -h
        · exact hZero ((isOpen_Ioo.preimage euclideanX_lipschitz.continuous).inter
            (isOpen_Iio.preimage hRegular)) ⟨hx,hDown⟩ (fun w hw =>
            actual_unrotated_collar_probe_zero_if_below hh hBottom
              (Ioo_subset_Icc_self hw.1) hw.2.le)
        · exact False.elim (hz ⟨hx,lt_of_le_of_ne (le_of_not_gt hDown) (fun e => hzBot e.symm),
            lt_of_le_of_ne (hRoof z hzS hx) hzTop⟩)

#print axioms actual_unrotated_collar_bulk_supported_in_fitted_opening
end SharpSteklov
