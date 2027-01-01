import RobinScaledSurplusReadout
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov RobinInterval
set_option maxHeartbeats 2000000
theorem localized_surplus_single (K:DiameterAlignedBody) {β:ℝ} (hβ:0<β) (i:Fin 2)
    (u:H1 (alignedRobinRegion K)) {g:ℝ→ℝ} (hg:Measurable g) :
    let r:=alignedLocalizationRadius K β
    let e:=alignedThickness K
    let c:=localizedCenter K β hβ
    (∫ s,localizedSurplusWeight K β hβ i g s*localizedEndpointTrace K β hβ u i s)=
      r^2*β*(∫ x in Ioo (0:ℝ) 1,
       (sqrt (1+(deriv (![K.floor,K.roof] i) x)^2)-1)*
       (g ((x-c)/r)/sqrt (r*e))*cos (evenRoot (sliceHalfWidth (K.floor x) (K.roof x)*β))*
       H1Trace (alignedRobinCentered K) u (endpointMap K i x)) := by
  dsimp only
  let r:=alignedLocalizationRadius K β
  let e:=alignedThickness K
  let c:=localizedCenter K β hβ
  have hr:0<r:=aligned_localization_radius_pos K hβ
  have he:0<e:=(aligned_thickness_spec K).2.1
  let B:=localizedSurplusWeight K β hβ i g
  rw [localized_endpoint_test_readout K hβ u i (localized_surplus_weight_measurable K hβ i hg)]
  change sqrt (r*e)/r*(∫ x in Ioo (0:ℝ) 1,B ((x-c)/r)*H1Trace (alignedRobinCentered K) u (endpointMap K i x))=_
  rw [←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
  have hX:localizedAxial K β hβ ((x-c)/r)=x:=by
    change c+r*((x-c)/r)=x
    field_simp [hr.ne'];ring
  have hM:(x-c)/r∈localizedProjection K β hβ:=by
    change localizedAxial K β hβ ((x-c)/r)∈Ioo (0:ℝ) 1
    rwa [hX]
  have hW:localizedWidth K β hβ ((x-c)/r)= (K.roof x-K.floor x)/e:=by
    unfold localizedWidth DiameterAlignedBody.width
    rw [hX]
  let d:=deriv (![K.floor,K.roof] i) x
  have hS:(e/r)*(r/e*d)=d:=by field_simp [he.ne',hr.ne']
  have H:=rational_surplus_eq (ρ:=e/r) (d:=r/e*d) (div_ne_zero he.ne' hr.ne')
  rw [hS] at H
  have hRoot:β*e*((K.roof x-K.floor x)/e)/2=sliceHalfWidth (K.floor x) (K.roof x)*β:=by
    unfold sliceHalfWidth
    field_simp [he.ne']
  unfold B localizedSurplusWeight
  rw [indicator_of_mem hM,hW,hRoot]
  unfold localizedGraphSlope
  rw [hX]
  change sqrt (r*e)/r*(β*e*rationalSurplus (e/r) (r/e*d)*g ((x-c)/r)*
   cos (evenRoot (sliceHalfWidth (K.floor x) (K.roof x)*β))*H1Trace (alignedRobinCentered K) u (endpointMap K i x))=_
  rw [←H]
  have hq:sqrt (r*e)^2=r*e:=Real.sq_sqrt (mul_nonneg hr.le he.le)
  have hs:0<sqrt (r*e):=Real.sqrt_pos.2 (mul_pos hr he)
  change _=r^2*β*((sqrt (1+d^2)-1)*(g ((x-c)/r)/sqrt (r*e))*
    cos (evenRoot (sliceHalfWidth (K.floor x) (K.roof x)*β))*H1Trace (alignedRobinCentered K) u (endpointMap K i x))
  field_simp [hr.ne',he.ne',hs.ne']
  rw [hq]
#print axioms localized_surplus_single
end RobinFull
