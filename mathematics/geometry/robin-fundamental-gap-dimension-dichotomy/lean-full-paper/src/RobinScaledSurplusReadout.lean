import RobinAlignedSurplusCoarea
import RobinLocalizedEndpointIdentity
import RobinLocalPhysicalModeTrial
import RobinCoreModeEndpointDecay
import RobinScaledSurplusCoefficient
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov RobinInterval
set_option maxHeartbeats 1900000
def localizedGraphSlope (K:DiameterAlignedBody) (β:ℝ) (hβ:0<β) (i:Fin 2) (s:ℝ):=
  alignedLocalizationRadius K β / alignedThickness K *
    deriv (![K.floor,K.roof] i) (localizedAxial K β hβ s)
def localizedSurplusWeight (K:DiameterAlignedBody) (β:ℝ) (hβ:0<β) (i:Fin 2) (g:ℝ→ℝ) (s:ℝ):=
  (localizedProjection K β hβ).indicator (fun s=>β*alignedThickness K * rationalSurplus (alignedThickness K/alignedLocalizationRadius K β)
    (localizedGraphSlope K β hβ i s) * g s *
    cos (evenRoot (β*alignedThickness K*localizedWidth K β hβ s/2))) s
theorem localized_surplus_weight_measurable (K:DiameterAlignedBody) {β:ℝ} (hβ:0<β) (i:Fin 2)
    {g:ℝ→ℝ} (hg:Measurable g) : Measurable (localizedSurplusWeight K β hβ i g) := by
  have hA:Measurable (localizedAxial K β hβ):=(continuous_const.add (continuous_const.mul continuous_id)).measurable
  have hD:Measurable (localizedGraphSlope K β hβ i):=measurable_const.mul ((measurable_deriv _).comp hA)
  let H (s:ℝ):=(alignedRoofExt K (localizedAxial K β hβ s)-alignedFloorExt K (localizedAxial K β hβ s))/alignedThickness K
  have hW:Measurable H:=(((aligned_roof_measurable K).comp hA).sub ((aligned_floor_measurable K).comp hA)).div_const _
  have hQ:Measurable (fun s=>rationalSurplus (alignedThickness K/alignedLocalizationRadius K β) (localizedGraphSlope K β hβ i s)):=by
    unfold rationalSurplus
    exact (hD.pow_const 2).div ((continuous_sqrt.measurable.comp (measurable_const.add ((measurable_const.mul hD).pow_const 2))).add measurable_const)
  have hm:MeasurableSet (localizedProjection K β hβ):=hA measurableSet_Ioo
  let B (s:ℝ):=β*alignedThickness K*rationalSurplus (alignedThickness K/alignedLocalizationRadius K β)
    (localizedGraphSlope K β hβ i s)*g s*cos (evenRoot (β*alignedThickness K*H s/2))
  have hB:Measurable B:=((measurable_const.mul hQ).mul hg).mul
    (continuous_cos.measurable.comp (even_root_continuous_all.measurable.comp ((measurable_const.mul hW).div_const _)))
  convert hB.indicator hm using 1
  funext s
  by_cases hs:s∈localizedProjection K β hβ
  · have hx:localizedAxial K β hβ s∈Ioo (0:ℝ) 1:=hs
    unfold localizedSurplusWeight B
    rw [indicator_of_mem hs,indicator_of_mem hs]
    simp [H,alignedRoofExt,alignedFloorExt,hx,localizedWidth,DiameterAlignedBody.width]
  · simp [localizedSurplusWeight,hs]
theorem localized_surplus_graph_chain (K:DiameterAlignedBody) {β:ℝ} (hβ:0<β) (i:Fin 2) (s:ℝ)
    (hD:DifferentiableAt ℝ (![K.floor,K.roof] i) (localizedAxial K β hβ s)) :
    deriv (![localizedFloor K β hβ,localizedRoof K β hβ] i) s=localizedGraphSlope K β hβ i s := by
  let r:=alignedLocalizationRadius K β
  let e:=alignedThickness K
  have hA:HasDerivAt (localizedAxial K β hβ) r s:=by
    simpa [localizedAxial,r] using (hasDerivAt_const s (localizedCenter K β hβ)).add ((hasDerivAt_id s).const_mul r)
  have H:=((hD.hasDerivAt.comp s hA).div_const e).deriv
  fin_cases i
  · change deriv (localizedFloor K β hβ) s=_
    change deriv (localizedFloor K β hβ) s=_ at H
    simpa [localizedGraphSlope,r,e,mul_div_right_comm,mul_comm] using H
  · change deriv (localizedRoof K β hβ) s=_
    change deriv (localizedRoof K β hβ) s=_ at H
    simpa [localizedGraphSlope,r,e,mul_div_right_comm,mul_comm] using H
#print axioms localized_surplus_weight_measurable
#print axioms localized_surplus_graph_chain
end RobinFull
