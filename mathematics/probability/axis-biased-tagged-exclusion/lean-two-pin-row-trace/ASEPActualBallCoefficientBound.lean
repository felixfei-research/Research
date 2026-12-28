import ASEPActualEnergyQuotient
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualJointBallCoeff (δ:ℝ) (u:JointOrbitSeq) (p:Fin 2→ℤ):
    actualJointBallProjection δ u p=
      ∫ t:UnitTorus2 in actualMomentumBall δ, mFourier (-p) t*jointMomentumSpectrum u t:=by
  unfold actualJointBallProjection jointSpectrumToOrbit
  rw [mFourierBasis_repr,mFourierCoeff]
  have he: (fun t:UnitTorus2=>mFourier (-p) t • ballSpectrum δ (jointMomentumSpectrum u) t)
      =ᵐ[volume] (actualMomentumBall δ).indicator (fun t=>mFourier (-p) t*jointMomentumSpectrum u t):=by
    filter_upwards [ballSpectrum_ae δ (jointMomentumSpectrum u)] with t ht
    rw [ht];by_cases h:t∈actualMomentumBall δ
    · simp [Set.indicator_of_mem h,smul_eq_mul]
    · simp [Set.indicator_of_notMem h]
  rw [integral_congr_ae he,integral_indicator (actualMomentumBall_measurable δ)]

theorem actualJointBallCoeff_sq (δ:ℝ) (u:JointOrbitSeq) (p:Fin 2→ℤ):
    ‖actualJointBallProjection δ u p‖^2≤volume.real (actualMomentumBall δ)*(∑' q:Fin 2→ℤ,‖u q‖^2):=by
  let μ:Measure UnitTorus2:=volume.restrict (actualMomentumBall δ)
  let a:=jointMomentumSpectrum u
  have ha:MemLp (fun t:UnitTorus2=>a t) 2 μ:=(Lp.memLp a).mono_measure Measure.restrict_le_self
  have hm:∀ t:UnitTorus2,‖mFourier (-p) t‖=1:=by
    intro t;simp only [mFourier,fourier_apply,ContinuousMap.coe_mk,norm_prod,Circle.norm_coe,Finset.prod_const_one]
  rw [actualJointBallCoeff,←jointSpectrumParseval]
  have h:=norm_integral_le_integral_norm (μ:=μ) (fun t:UnitTorus2=>mFourier (-p) t*a t)
  simp only [norm_mul,hm,one_mul] at h
  have h2:Real.HolderConjugate (2:ℝ) 2:=by norm_num [Real.holderConjugate_iff]
  have hha:MemLp (fun t:UnitTorus2=>‖a t‖) (ENNReal.ofReal 2) μ:=by simpa using ha.norm
  have hb:MemLp (fun _:UnitTorus2=>(1:ℝ)) (ENNReal.ofReal 2) μ:=memLp_const 1
  have hh:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) h2 (Eventually.of_forall fun t=>norm_nonneg (a t)) (Eventually.of_forall fun _=>zero_le_one) hha hb
  simp only [mul_one,integral_const,smul_eq_mul] at hh
  norm_num at hh
  rw [←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at hh
  have hn:0≤∫ t,‖a t‖^2 ∂μ:=integral_nonneg fun t=>sq_nonneg _
  have hμ:0≤μ.real Set.univ:=ENNReal.toReal_nonneg
  have hc:=h.trans hh
  have hs:‖∫ t:UnitTorus2,mFourier (-p) t*a t ∂μ‖^2≤(∫ t,‖a t‖^2 ∂μ)*μ.real Set.univ:=by
    have hq:‖∫ t:UnitTorus2,mFourier (-p) t*a t ∂μ‖^2≤(√(∫ t,‖a t‖^2 ∂μ)*√(μ.real Set.univ))^2:=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hc
    rwa [mul_pow,Real.sq_sqrt hn,Real.sq_sqrt hμ] at hq
  change ‖∫ t:UnitTorus2,mFourier (-p) t*a t ∂μ‖^2≤_
  have he:μ.real Set.univ=volume.real (actualMomentumBall δ):=by simp [μ,Measure.real]
  rw [he,mul_comm] at hs
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  apply integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _=>sq_nonneg _)
  have hI:Integrable (fun t=>‖a t‖^(2:ℝ≥0∞).toReal) volume:=(Lp.memLp a).integrable_norm_rpow (by norm_num) (by norm_num)
  simpa using hI

#print axioms actualJointBallCoeff_sq
end
end ASEPTwoPin
