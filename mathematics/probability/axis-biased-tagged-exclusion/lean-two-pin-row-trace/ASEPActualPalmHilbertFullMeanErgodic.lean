import ASEPActualPalmHilbertMeanErgodic
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology intervalIntegral
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmHilbertFullMeanErgodic (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2):
    Tendsto (fun t=>actualPalmHilbertTimeAverage ρ hρ hρ1 p hp hpos t f) atTop
      (𝓝 ((f ∅) • actualPalmCylinderLp ∅ actualPalmUnitCoeff actualPalmUnitCoeffSupport)):=by
  let S:=actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos
  let k:GlobalCloudL2:=(f ∅) • actualPalmCylinderLp ∅ actualPalmUnitCoeff actualPalmUnitCoeffSupport
  have hk:k ∅=f ∅:=by change f ∅*actualPalmUnitCoeff ∅=f ∅;simp [actualPalmUnitCoeff]
  have hc:(f-k) ∅=0:=by change f ∅-k ∅=0;rw [hk,sub_self]
  have h:=actualPalmHilbertCenteredMeanErgodic ρ hρ hρ1 p hp hpos (f-k) hc
  have hh:=h.add (tendsto_const_nhds (x:=k))
  simp only [zero_add] at hh
  apply Tendsto.congr' _ hh
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  unfold actualPalmHilbertTimeAverage
  change t⁻¹ • (∫x in 0..t,S.P x (f-k))+k=t⁻¹ • (∫x in 0..t,S.P x f)
  have hint (u:GlobalCloudL2):IntervalIntegrable (fun x=>S.P x u) volume 0 t:=by
    apply ContinuousOn.intervalIntegrable;rw [uIcc_of_le ht.le];exact (S.strongContinuous u).mono (fun x hx=>hx.1)
  simp_rw [map_sub]
  rw [intervalIntegral.integral_sub (hint f) (hint k),smul_sub]
  have hki:(∫x in 0..t,S.P x k)=t • k:=by
    have he:(∫x in 0..t,k)=t • k:=by rw [intervalIntegral.integral_const,sub_zero]
    rw [←he]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ht.le] at hx
    change actualPalmHilbertSemigroupReal ρ hρ hρ1 p hp x k=k
    unfold k
    rw [map_smul,actualPalmHilbertUnitInvariant ρ hρ hρ1 p hp x hx.1]
  rw [hki,smul_smul,inv_mul_cancel₀ ht.ne',one_smul]
  abel

#print axioms actualPalmHilbertFullMeanErgodic
end
end ASEPTwoPin
