import ASEPActualJointCloudBallRange
open Finset BigOperators ENNReal MeasureTheory Set Filter UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem mFourier_point_norm (p:Fin 2→ℤ) (z:UnitTorus2):‖mFourier p z‖=1:=by
  unfold mFourier
  simp only [ContinuousMap.coe_mk,norm_prod,fourier_apply,Circle.norm_coe,Finset.prod_const_one]

theorem jointMonomial_memLp (p:Fin 2→ℤ) (v:TorusL2):
    MemLp (fun z:UnitTorus2=>mFourier p z*v z) 2 volume:=by
  apply (Lp.memLp v).mono
  · exact (mFourier p).continuous.aestronglyMeasurable.mul (Lp.memLp v).aestronglyMeasurable
  · apply Filter.Eventually.of_forall;intro z
    rw [norm_mul,mFourier_point_norm,one_mul]

def jointSpectralShift (p:Fin 2→ℤ) (v:TorusL2):TorusL2:=(jointMonomial_memLp p v).toLp _
theorem jointSpectralShift_ae (p:Fin 2→ℤ) (v:TorusL2):
    (jointSpectralShift p v:UnitTorus2→ℂ)=ᵐ[volume] fun z=>mFourier p z*v z:=
  (jointMonomial_memLp p v).coeFn_toLp

theorem jointSpectrumToOrbit_shift (p k:Fin 2→ℤ) (v:TorusL2):
    jointSpectrumToOrbit (jointSpectralShift p v) k=jointSpectrumToOrbit v (k-p):=by
  unfold jointSpectrumToOrbit
  rw [mFourierBasis_repr,mFourierBasis_repr,mFourierCoeff,mFourierCoeff]
  apply integral_congr_ae
  filter_upwards [jointSpectralShift_ae p v] with z hz
  rw [hz];simp only [smul_eq_mul]
  rw [←mul_assoc,←mFourier_add,show -k+p=-(k-p) by abel]

def actualJointShift (p:Fin 2→ℤ) (u:JointOrbitSeq):JointOrbitSeq:=jointSpectrumToOrbit (jointSpectralShift p (jointMomentumSpectrum u))

theorem actualJointShift_val (p k:Fin 2→ℤ) (u:JointOrbitSeq):
    actualJointShift p u k=u (k-p):=by rw [actualJointShift,jointSpectrumToOrbit_shift,jointSpectrumToOrbit_inverse]

theorem ballSpectrum_shift (p:Fin 2→ℤ) (δ:ℝ) (v:TorusL2):
    ballSpectrum δ (jointSpectralShift p v)=jointSpectralShift p (ballSpectrum δ v):=by
  apply Lp.ext
  filter_upwards [ballSpectrum_ae δ (jointSpectralShift p v),jointSpectralShift_ae p (ballSpectrum δ v),
    ballSpectrum_ae δ v,jointSpectralShift_ae p v] with z ha hb hc hd
  rw [ha,hb,hc]
  by_cases h:z∈actualMomentumBall δ
  · simp [Set.indicator_of_mem h,hd]
  · simp [Set.indicator_of_notMem h]

theorem actualBallProjectionShift (δ:ℝ) (p:Fin 2→ℤ) (u:JointOrbitSeq):
    actualJointBallProjection δ (actualJointShift p u)=actualJointShift p (actualJointBallProjection δ u):=by
  unfold actualJointBallProjection actualJointShift
  rw [jointMomentumSpectrum_inverse,jointMomentumSpectrum_inverse,ballSpectrum_shift]

theorem ballSpectrum_sub (δ:ℝ) (v w:TorusL2):
    ballSpectrum δ (v-w)=ballSpectrum δ v-ballSpectrum δ w:=by
  apply Lp.ext
  filter_upwards [ballSpectrum_ae δ (v-w),Lp.coeFn_sub (ballSpectrum δ v) (ballSpectrum δ w),
    ballSpectrum_ae δ v,ballSpectrum_ae δ w,Lp.coeFn_sub v w] with t ha hb hc hd he
  rw [ha,hb]
  change (actualMomentumBall δ).indicator (⇑(v-w)) t=(ballSpectrum δ v) t-(ballSpectrum δ w) t
  rw [hc,hd]
  by_cases ht:t∈actualMomentumBall δ
  · simp only [Set.indicator_of_mem ht];exact he
  · simp [Set.indicator_of_notMem ht]

theorem actualBallProjectionSub (δ:ℝ) (u w:JointOrbitSeq):
    actualJointBallProjection δ (u-w)=actualJointBallProjection δ u-actualJointBallProjection δ w:=by
  unfold actualJointBallProjection jointMomentumSpectrum jointSpectrumToOrbit
  rw [map_sub,ballSpectrum_sub,map_sub]

#print axioms actualBallProjectionShift
#print axioms actualBallProjectionSub
end
end ASEPTwoPin
