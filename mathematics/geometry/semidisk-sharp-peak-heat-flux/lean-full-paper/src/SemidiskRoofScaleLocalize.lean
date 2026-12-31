import SemidiskRoofWeightSupport
import SemidiskRoofNormal
noncomputable section
open Set Filter MeasureTheory Metric SharpSteklov
open scoped NNReal ENNReal Topology
namespace SemidiskPhysical

theorem coord_inverse_dist_bound (x y:Plane) : dist x y≤2*dist (coordLinear x) (coordLinear y) := by
  rw [dist_eq_norm,dist_eq_norm,←map_sub]
  let z:=x-y
  change ‖z‖≤2*‖coordLinear z‖
  have H:=norm_sq_coords z
  rw [←coordLinear_apply] at H
  have h1:|(coordLinear z).1|≤‖coordLinear z‖:=le_max_left _ _
  have h2:|(coordLinear z).2|≤‖coordLinear z‖:=le_max_right _ _
  have hp:0≤‖coordLinear z‖:=norm_nonneg _
  have H1:=sq_le_sq.mpr (show |(coordLinear z).1|≤|‖coordLinear z‖| by rwa [abs_of_nonneg hp])
  have H2:=sq_le_sq.mpr (show |(coordLinear z).2|≤|‖coordLinear z‖| by rwa [abs_of_nonneg hp])
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith

theorem roof_spatial_abscissa_bound {Ω:Set Point} (P:PhysicalDiameterChart Ω) {e t s:ℝ}
    (ht:t∈roofTrim e) (hs:s∈roofTrim e) :
    P.D*dist s t≤2*dist (coordLinear (actualRoofCurve P e s)) (coordLinear (actualRoofCurve P e t)) := by
  have H:=euclideanX_lipschitz.dist_le_mul (euclideanGraph P.body.roof s) (euclideanGraph P.body.roof t)
  change dist s t≤1*dist (euclideanGraph P.body.roof s) (euclideanGraph P.body.roof t) at H
  rw [one_mul] at H
  calc
    _≤P.D*dist (euclideanGraph P.body.roof s) (euclideanGraph P.body.roof t):=mul_le_mul_of_nonneg_left H P.positive.le
    _=dist (actualRoofCurve P e s) (actualRoofCurve P e t):=by rw [roofCurve_apply P hs,roofCurve_apply P ht,physicalChart_inv_dist]
    _≤_:=coord_inverse_dist_bound _ _

theorem roof_scaled_source_localize {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (P:PhysicalDiameterChart Ω)
    {e t:ℝ} (he:0<e) (ht:t∈Ioo e (1-e))
    (φ:Point→ℝ) (hφ:Continuous φ) (hc:HasCompactSupport φ) :
    let o:=coordLinear (actualRoofCurve P e t)
    ∀ᶠ r:ℝ in 𝓝[>] 0,
      (∫ q,φ (r⁻¹•(q-o)) ∂greenBoundaryMeasure ho hb hn hconv u hu)=
      ∫ z in actualRoofCurve P e '' roofTrim e,
        actualEuclideanFlux ho hb hn hconv u hu z*φ (r⁻¹•(coordLinear z-o)) ∂Measure.hausdorffMeasure 1 := by
  let p:=actualRoofCurve P e t
  let o:=coordLinear p
  let I:=actualRoofCurve P e '' roofTrim e
  obtain ⟨M,hM⟩:=hc.isBounded.exists_norm_le
  let R:=max M 1
  have hR:0<R:=zero_lt_one.trans_le (le_max_right _ _)
  have hS:tsupport φ⊆closedBall 0 R:=fun x hx=>by
    rw [mem_closedBall,dist_zero_right]
    exact (hM x hx).trans (le_max_left _ _)
  have hNear:=actualRoof_local_full_boundary P he ht
  obtain ⟨δ,hδ,hBall⟩:=Metric.mem_nhds_iff.mp hNear
  have hE:∀ᶠ r:ℝ in 𝓝[>] 0,r<δ/(2*R):=
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 (0:ℝ)) (Iio_mem_nhds (div_pos hδ (by positivity)))
  have hI:MeasurableSet I:=((isCompact_Icc : IsCompact (roofTrim e)).image_of_continuousOn (roofCurve_lip P he).continuousOn).measurableSet
  have hFront:I⊆physicalCoord ⁻¹' frontier Ω:=roofCurve_frontier P he
  filter_upwards [self_mem_nhdsWithin,hE] with r hr hSmall
  have hr:0<r:=hr
  let f:Point→ℝ:=fun q=>φ (r⁻¹•(q-o))
  rw [actual_flux_integral_plane ho hb hn hconv u hu f (hφ.measurable.comp (measurable_const.smul (measurable_id.sub measurable_const)))]
  change (∫ z,actualEuclideanFlux ho hb hn hconv u hu z*φ (r⁻¹•(coordLinear z-o)) ∂euclideanSurface Ω)=_
  let G:Plane→ℝ:=fun z=>actualEuclideanFlux ho hb hn hconv u hu z*φ (r⁻¹•(coordLinear z-o))
  have hRestr:(euclideanSurface Ω).restrict I=(Measure.hausdorffMeasure 1).restrict I:=by
    rw [euclideanSurface,Measure.restrict_restrict hI,inter_eq_left.mpr hFront]
  change (∫ z,G z ∂euclideanSurface Ω)=∫ z in I,G z ∂Measure.hausdorffMeasure 1
  rw [←hRestr,←integral_indicator hI]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=Measure.hausdorffMeasure 1) (physicalCoord.continuous.measurable isClosed_frontier.measurableSet)] with z hz
  by_cases hzI:z∈I
  · simp [indicator_of_mem hzI]
  · rw [indicator_of_notMem hzI]
    have h0:φ (r⁻¹•(coordLinear z-o))=0:=by
      by_contra hφnz
      have H:=hS (subset_tsupport φ hφnz)
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),←div_eq_inv_mul] at H
      have H1:‖coordLinear z-o‖≤R*r:=(div_le_iff₀ hr).mp H
      have hh:=coord_inverse_dist_bound z p
      rw [dist_eq_norm] at hh
      change dist z p≤2*‖coordLinear z-o‖ at hh
      have H2:dist z p<δ:=hh.trans_lt (by
        have H3: r*(2*R)<δ:=(lt_div_iff₀ (by positivity : 0<2*R)).mp hSmall
        linarith)
      exact hzI (hBall H2 hz)
    simp [G,h0]

#print axioms coord_inverse_dist_bound
#print axioms roof_spatial_abscissa_bound
#print axioms roof_scaled_source_localize
end SemidiskPhysical
