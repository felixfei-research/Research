import SemidiskGlobalTangentAE
noncomputable section
open Set Filter MeasureTheory Metric SharpSteklov SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

theorem actual_tangent_ae_plane {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (P:PhysicalDiameterChart Ω) :
    ∀ᵐ z ∂euclideanSurface Ω,
      ActualTangentDatum Ω (greenBoundaryMeasure ho hb hn hconv u hu)
        (actualNormalFlux ho hb hn hconv u hu) (euclideanCoordinates z) := by
  let σ:Measure Plane:=Measure.hausdorffMeasure 1
  let prop:=fun z:Plane=>ActualTangentDatum Ω (greenBoundaryMeasure ho hb hn hconv u hu)
        (actualNormalFlux ho hb hn hconv u hu) (euclideanCoordinates z)
  have hPatch (Q:PhysicalDiameterChart Ω) (k:ℕ):∀ᵐ z ∂σ,
      z∈actualRoofCurve Q (roofEpsilon k) '' roofTrim (roofEpsilon k)→prop z:=by
    have H:=actual_roof_tangent_ae_patch ho hb hn hconv u hu Q (roofEpsilon_pos k)
    have hM:MeasurableSet (actualRoofCurve Q (roofEpsilon k) '' roofTrim (roofEpsilon k)):=(isCompact_Icc.image_of_continuousOn (roofCurve_lip Q (roofEpsilon_pos k)).continuousOn).measurableSet
    rw [ae_restrict_iff' hM] at H
    exact H
  have h1:∀ᵐ z ∂σ,∀ k:ℕ,z∈actualRoofCurve P (roofEpsilon k) '' roofTrim (roofEpsilon k)→prop z:=
    ae_all_iff.2 (hPatch P)
  have h2:∀ᵐ z ∂σ,∀ k:ℕ,z∈actualRoofCurve P.mirror (roofEpsilon k) '' roofTrim (roofEpsilon k)→prop z:=
    ae_all_iff.2 (hPatch P.mirror)
  have h3:∀ᵐ z ∂σ,z∉({P.F.symm (planeCart 0 0),P.F.symm (planeCart 1 0)}:Set Plane):=by
    have hsingle (p:Plane):σ {p}=0:=by
      have hL:LipschitzOnWith 0 (fun _:ℝ=>p) ({0}:Set ℝ):=by
        apply LipschitzOnWith.of_dist_le_mul
        intro x hx y hy; simp
      have H:=hL.hausdorffMeasure_image_le (d:=(1:ℝ)) zero_le_one
      rw [hausdorffMeasure_real,ENNReal.rpow_one] at H
      simp at H
      exact H
    have hA:∀ᵐ z ∂σ,z≠P.F.symm (planeCart 0 0):=by rw [ae_iff];simpa using hsingle (P.F.symm (planeCart 0 0))
    have hB:∀ᵐ z ∂σ,z≠P.F.symm (planeCart 1 0):=by rw [ae_iff];simpa using hsingle (P.F.symm (planeCart 1 0))
    filter_upwards [hA,hB] with z hz hw
    simp [hz,hw]
  change ∀ᵐ z ∂σ.restrict (physicalCoord ⁻¹' frontier Ω),prop z
  rw [ae_restrict_iff' (physicalCoord.measurable isClosed_frontier.measurableSet)]
  filter_upwards [h1,h2,h3] with z hz hw he hFront
  rcases actualRoof_cover_except_ends P hFront with (hEnd|hUp)|hDown
  · exact (he hEnd).elim
  · obtain ⟨k,hk⟩:=mem_iUnion.mp hUp
    exact hz k hk
  · obtain ⟨k,hk⟩:=mem_iUnion.mp hDown
    exact hw k hk

theorem actual_tangent_ae {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (P:PhysicalDiameterChart Ω) :
    ∀ᵐ o ∂euclideanBoundaryMeasure Ω,
      ActualTangentDatum Ω (greenBoundaryMeasure ho hb hn hconv u hu)
        (actualNormalFlux ho hb hn hconv u hu) o := by
  have hMap:Measure.map euclideanCoordinates.symm (euclideanBoundaryMeasure Ω)=euclideanSurface Ω:=by
    rw [←actual_surface_map Ω,Measure.map_map euclideanCoordinates.symm.measurable euclideanCoordinates.measurable]
    simp
  have H:=actual_tangent_ae_plane ho hb hn hconv u hu P
  rw [←hMap] at H
  filter_upwards [ae_of_ae_map euclideanCoordinates.symm.measurable.aemeasurable H] with o ho'
  simpa using ho' 

#print axioms actual_tangent_ae_plane
#print axioms actual_tangent_ae
end SemidiskPhysical
