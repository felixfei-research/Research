import ASEPActualPartialFourierCoefficient
open Finset BigOperators ENNReal MeasureTheory Set Filter TopologicalSpace UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

def realMomentumDisk (δ:ℝ):Set (ℝ×ℝ):=
  (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ) ∩ {q|q.1^2+q.2^2≤δ^2}
def realToUnitTorus (q:ℝ×ℝ):UnitTorus2:=
  ![unitToMomentum.symm (q.1:MomentumCircle),unitToMomentum.symm (q.2:MomentumCircle)]

theorem realToUnitTorus_continuous : Continuous realToUnitTorus:=by
  apply continuous_pi;intro i
  fin_cases i
  · exact unitToMomentum.symm.continuous.comp ((AddCircle.continuous_mk' (2*Real.pi)).comp continuous_fst)
  · exact unitToMomentum.symm.continuous.comp ((AddCircle.continuous_mk' (2*Real.pi)).comp continuous_snd)

def actualMomentumBall (δ:ℝ):Set UnitTorus2:=realToUnitTorus '' realMomentumDisk δ
theorem actualMomentumBall_measurable (δ:ℝ):MeasurableSet (actualMomentumBall δ):=by
  have hc:IsCompact (realMomentumDisk δ):=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
  exact (hc.image realToUnitTorus_continuous).isClosed.measurableSet

theorem actualBall_verticalBand (δ:ℝ) (z:UnitTorus2) (hz:z∈actualMomentumBall δ):
    unitToMomentum (z 1)∈momentumBand δ:=by
  obtain ⟨q,hq,rfl⟩:=hz
  have hq':q.2∈Set.Icc (-δ) δ:=hq.1.2
  exact ⟨q.2,hq',by unfold realToUnitTorus;simp⟩

abbrev JointOrbitSeq := lp (fun _:Fin 2→ℤ=>ℂ) 2

def jointMomentumSpectrum (u:JointOrbitSeq):TorusL2:=mFourierBasis.repr.symm u
def jointSpectrumToOrbit (v:TorusL2):JointOrbitSeq:=mFourierBasis.repr v
def ballSpectrum (δ:ℝ) (v:TorusL2):TorusL2:=
  ((Lp.memLp v).indicator (actualMomentumBall_measurable δ)).toLp ((actualMomentumBall δ).indicator v)
def actualJointBallProjection (δ:ℝ) (u:JointOrbitSeq):JointOrbitSeq:=
  jointSpectrumToOrbit (ballSpectrum δ (jointMomentumSpectrum u))

theorem ballSpectrum_ae (δ:ℝ) (v:TorusL2):
    (ballSpectrum δ v:UnitTorus2→ℂ)=ᵐ[volume](actualMomentumBall δ).indicator v:=
  ((Lp.memLp v).indicator (actualMomentumBall_measurable δ)).coeFn_toLp

theorem ballSpectrum_verticalSupport (δ:ℝ) (v:TorusL2):
    ∀ᵐ z:UnitTorus2 ∂volume, unitToMomentum (z 1)∉momentumBand δ→ballSpectrum δ v z=0:=by
  filter_upwards [ballSpectrum_ae δ v] with z hz hn
  rw [hz,Set.indicator_of_notMem (fun h=>hn (actualBall_verticalBand δ z h))]

theorem partialVertical_band_support (δ:ℝ) (m:ℤ) (v:TorusL2):
    ∀ᵐ y:UnitAddCircle ∂volume,unitToMomentum y∉momentumBand δ→partialVerticalSpectrum m (ballSpectrum δ v) y=0:=by
  have he:∀ᵐ q:UnitAddCircle×UnitAddCircle ∂(volume.prod volume),
      unitToMomentum q.2∉momentumBand δ→productSpectrum (ballSpectrum δ v) q=0:=by
    have h:=(MeasurePreserving.symm torusPair torusPair_measurePreserving).quasiMeasurePreserving.ae (ballSpectrum_verticalSupport δ v)
    filter_upwards [h] with q hq hn
    apply hq
    have heq:(torusPair.symm q) 1=q.2:=by unfold torusPair;rw [MeasurableEquiv.piFinTwo_symm_apply];rfl
    rwa [heq]
  have hs:∀ᵐ q:UnitAddCircle×UnitAddCircle ∂(volume.prod volume),
      unitToMomentum q.1∉momentumBand δ→productSpectrum (ballSpectrum δ v) (q.2,q.1)=0:=
    (Measure.measurePreserving_swap (μ:=(volume:Measure UnitAddCircle)) (ν:=volume)).quasiMeasurePreserving.ae he
  have h:=Measure.ae_ae_of_ae_prod hs
  filter_upwards [h] with y hy hn
  unfold partialVerticalSpectrum
  have hz:(fun x:UnitAddCircle=>horizontalMode m (ballSpectrum δ v) (x,y))=ᵐ[volume] (fun _=>0):=by
    filter_upwards [hy] with x hx
    unfold horizontalMode
    rw [hx hn,mul_zero]
  rw [integral_congr_ae hz,integral_zero]

theorem partialMomentum_band_fixed (δ:ℝ) (m:ℤ) (v:TorusL2):
    bandSpectrum δ (partialMomentumLp m (ballSpectrum δ v))=partialMomentumLp m (ballSpectrum δ v):=by
  have h:∀ᵐ y:MomentumCircle ∂AddCircle.haarAddCircle,
    y∉momentumBand δ→partialMomentumFn m (ballSpectrum δ v) y=0:=by
    have he:=(MeasurePreserving.symm unitToMomentum.toMeasurableEquiv actualUnitScaleMPUnit).quasiMeasurePreserving.ae (partialVertical_band_support δ m v)
    filter_upwards [he] with y hy hn
    apply hy
    simpa using hn
  apply Lp.ext
  filter_upwards [bandSpectrum_ae δ (partialMomentumLp m (ballSpectrum δ v)),
    (partialMomentum_memLp m (ballSpectrum δ v)).coeFn_toLp,h] with y h1 h2 hz
  rw [h1]
  by_cases hy:y∈momentumBand δ
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy]
    change partialMomentumLp m (ballSpectrum δ v) y=partialMomentumFn m (ballSpectrum δ v) y at h2
    rw [h2,hz hy]

theorem jointBallProjection_slice (δ:ℝ) (u:JointOrbitSeq) (m k:ℤ):
    actualJointBallProjection δ u (jointIndex m k)=
      spectrumToOrbit (partialMomentumLp m (ballSpectrum δ (jointMomentumSpectrum u))) k:=by
  rw [actualPartialMomentumCoeff]
  unfold actualJointBallProjection jointSpectrumToOrbit
  rw [mFourierBasis_repr]

theorem actualBallSliceFixed (δ:ℝ) (u:JointOrbitSeq) (m:ℤ):
    actualOrbitMomentumProjection δ (spectrumToOrbit (partialMomentumLp m (ballSpectrum δ (jointMomentumSpectrum u))))=
      spectrumToOrbit (partialMomentumLp m (ballSpectrum δ (jointMomentumSpectrum u))):=by
  unfold actualOrbitMomentumProjection
  rw [momentumSpectrum_inverse,partialMomentum_band_fixed]

#print axioms actualMomentumBall_measurable
#print axioms actualBall_verticalBand
#print axioms actualBallSliceFixed
end
end ASEPTwoPin
