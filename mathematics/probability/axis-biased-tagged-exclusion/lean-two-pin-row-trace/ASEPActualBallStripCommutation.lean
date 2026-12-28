import ASEPActualLowParentPinShiftMass
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance (p:Prop):Decidable p:=Classical.propDecidable p
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩

def actualJointVerticalBand (δ:ℝ):Set UnitTorus2:={z|unitToMomentum (z 1)∈momentumBand δ}
theorem actualJointVerticalBand_measurable (δ:ℝ):MeasurableSet (actualJointVerticalBand δ):=
  (momentumBand_measurable δ).preimage (unitToMomentum.measurable.comp (measurable_pi_apply 1))
def actualJointVerticalSpectrum (δ:ℝ) (v:TorusL2):TorusL2:=
  ((Lp.memLp v).indicator (actualJointVerticalBand_measurable δ)).toLp ((actualJointVerticalBand δ).indicator v)
theorem actualJointVerticalSpectrum_ae (δ:ℝ) (v:TorusL2):
    (actualJointVerticalSpectrum δ v:UnitTorus2→ℂ)=ᵐ[volume](actualJointVerticalBand δ).indicator v:=
  ((Lp.memLp v).indicator (actualJointVerticalBand_measurable δ)).coeFn_toLp

theorem actualPartialVerticalSpectrumStrip (δ:ℝ) (m:ℤ) (v:TorusL2):
    ∀ᵐ y:UnitAddCircle ∂volume,partialVerticalSpectrum m (actualJointVerticalSpectrum δ v) y=
      if unitToMomentum y∈momentumBand δ then partialVerticalSpectrum m v y else 0:=by
  have hp:∀ᵐ q:UnitAddCircle×UnitAddCircle ∂(volume.prod volume),
      productSpectrum (actualJointVerticalSpectrum δ v) q=
        if unitToMomentum q.2∈momentumBand δ then productSpectrum v q else 0:=by
    have h:=(MeasurePreserving.symm torusPair torusPair_measurePreserving).quasiMeasurePreserving.ae (actualJointVerticalSpectrum_ae δ v)
    filter_upwards [h] with q hq
    unfold productSpectrum
    rw [hq]
    have heq:(torusPair.symm q) 1=q.2:=by unfold torusPair;rw [MeasurableEquiv.piFinTwo_symm_apply];rfl
    have hh:torusPair.symm q∈actualJointVerticalBand δ ↔ unitToMomentum q.2∈momentumBand δ:=by change unitToMomentum (torusPair.symm q 1)∈momentumBand δ ↔ unitToMomentum q.2∈momentumBand δ;rw [heq]
    by_cases hM:unitToMomentum q.2∈momentumBand δ
    · rw [Set.indicator_of_mem (hh.2 hM),if_pos hM]
    · rw [Set.indicator_of_notMem (fun h=>hM (hh.1 h)),if_neg hM]
  have hs:∀ᵐ q:UnitAddCircle×UnitAddCircle ∂(volume.prod volume),
      productSpectrum (actualJointVerticalSpectrum δ v) (q.2,q.1)=
        if unitToMomentum q.1∈momentumBand δ then productSpectrum v (q.2,q.1) else 0:=
    (Measure.measurePreserving_swap (μ:=(volume:Measure UnitAddCircle)) (ν:=volume)).quasiMeasurePreserving.ae hp
  have h:=Measure.ae_ae_of_ae_prod hs
  filter_upwards [h] with y hy
  unfold partialVerticalSpectrum
  by_cases hM:unitToMomentum y∈momentumBand δ
  · rw [if_pos hM]
    apply integral_congr_ae
    filter_upwards [hy] with x hx
    unfold horizontalMode
    rw [hx,if_pos hM]
  · rw [if_neg hM]
    have hz:(fun x:UnitAddCircle=>horizontalMode m (actualJointVerticalSpectrum δ v) (x,y))=ᵐ[volume] (fun _=>0):=by
      filter_upwards [hy] with x hx
      unfold horizontalMode
      rw [hx,if_neg hM,mul_zero]
    rw [integral_congr_ae hz,integral_zero]

theorem actualPartialMomentumSpectrumStrip (δ:ℝ) (m:ℤ) (v:TorusL2):
    partialMomentumLp m (actualJointVerticalSpectrum δ v)=bandSpectrum δ (partialMomentumLp m v):=by
  have h:∀ᵐ y:MomentumCircle ∂AddCircle.haarAddCircle,
    partialMomentumFn m (actualJointVerticalSpectrum δ v) y=if y∈momentumBand δ then partialMomentumFn m v y else 0:=by
    have he:=(MeasurePreserving.symm unitToMomentum.toMeasurableEquiv actualUnitScaleMPUnit).quasiMeasurePreserving.ae (actualPartialVerticalSpectrumStrip δ m v)
    filter_upwards [he] with y hy
    unfold partialMomentumFn
    simpa using hy
  apply Lp.ext
  filter_upwards [(partialMomentum_memLp m (actualJointVerticalSpectrum δ v)).coeFn_toLp,
    bandSpectrum_ae δ (partialMomentumLp m v),(partialMomentum_memLp m v).coeFn_toLp,h] with y h1 h2 h3 hy
  change partialMomentumLp m (actualJointVerticalSpectrum δ v) y=partialMomentumFn m (actualJointVerticalSpectrum δ v) y at h1
  change partialMomentumLp m v y=partialMomentumFn m v y at h3
  rw [h1,hy,h2]
  by_cases hm:y∈momentumBand δ <;> simp [hm,h3]

theorem actualJointBallVerticalSpectrumIdentity (δ:ℝ) (v:TorusL2):
    ballSpectrum δ (actualJointVerticalSpectrum δ v)=ballSpectrum δ v:=by
  apply Lp.ext
  filter_upwards [ballSpectrum_ae δ (actualJointVerticalSpectrum δ v),ballSpectrum_ae δ v,actualJointVerticalSpectrum_ae δ v] with z h1 h2 h3
  rw [h1,h2]
  by_cases hz:z∈actualMomentumBall δ
  · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz,h3,Set.indicator_of_mem (show z∈actualJointVerticalBand δ from actualBall_verticalBand δ z hz)]
  · simp [hz]

#print axioms actualPartialMomentumSpectrumStrip
#print axioms actualJointBallVerticalSpectrumIdentity
end
end ASEPTwoPin
