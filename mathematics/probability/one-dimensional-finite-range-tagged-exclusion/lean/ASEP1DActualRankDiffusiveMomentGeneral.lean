import ASEP1DActualRankDiffusiveMoment
import ASEP1DRankDriftDiffusiveNormGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualOrderRank_diffusiveMoment_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hControl:RankControlAll S p δ)
    (hS0:0∉S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (hpos:0<∑z∈S,p z)
    (T:NNReal) (hT:0<T):
    (∫a,(actualOrderRank S a T:ℝ)^2∂pathLaw S ρ hρ hρ1 p hp)≤
      (Real.sqrt (rankSquareCoefficientBound S p)+3*Real.sqrt (2*rankDualEnergyConstant_general S p δ L/δ)+Real.sqrt (4*rankDualEnergyConstant_general S p δ L/δ))^2*(T:ℝ):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let M:=(actualRankMartingale_squareIntegrable S hS0 ρ hρ hρ1 p hp hpos T).toLp (actualRankMartingale S p hp T)
  let F:=rankDriftCylinderVector S hS0 p hp L (by omega) hZ
  let D:=lineCylinderIntegralL2 true S ρ hρ hρ1 p hp F T
  let C:=rankSquareCoefficientBound S p
  have hc:0≤C:=by
    have H:=rankSquareCoefficient_bound S p hp (fun _=>false)
    exact (abs_nonneg _).trans H
  have hM:‖M‖≤Real.sqrt C*Real.sqrt (T:ℝ):=by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hc,Real.sq_sqrt (NNReal.coe_nonneg T),Lp2_normSq_integral]
    have E:∀ᵐa∂μ,(M a)^2=(actualRankMartingale S p hp T a)^2:=by
      filter_upwards [MemLp.coeFn_toLp (actualRankMartingale_squareIntegrable S hS0 ρ hρ hρ1 p hp hpos T)] with a e
      exact congrArg (fun x:ℝ=>x^2) e
    rw [integral_congr_ae E]
    exact actualRankMartingale_terminalMomentBound S hS0 ρ hρ hρ1 p hp hpos T
  have hD:=actualRankDrift_diffusiveNorm_general ρ hρ hρ1 S p hp δ hδ hControl hS0 L hL hZ hpos T hT
  have E:∀ᵐa∂μ,(M+D) a=(actualOrderRank S a T:ℝ):=by
    filter_upwards [Lp.coeFn_add M D,MemLp.coeFn_toLp (actualRankMartingale_squareIntegrable S hS0 ρ hρ hρ1 p hp hpos T),MemLp.coeFn_toLp (lineCylinderIntegral_memLp true S ρ hρ hρ1 p hp F T),actualRankMartingale_exactAllAE S hS0 ρ hρ hρ1 p hp,actualOrderRank_initial S ρ hρ hρ1 p hp] with a e1 e2 e3 e4 e5
    change D a=_ at e3
    rw [e1,Pi.add_apply,e2,e3,e4 T,e5,sub_zero]
    change (↑(actualOrderRank S a T):ℝ)-actualRankDriftIntegral S p a 0 T+actualRankDriftIntegral S p a 0 T=_
    ring
  have hNorm:‖M+D‖≤(Real.sqrt C+3*Real.sqrt (2*rankDualEnergyConstant_general S p δ L/δ)+Real.sqrt (4*rankDualEnergyConstant_general S p δ L/δ))*Real.sqrt (T:ℝ):=by
    refine (norm_add_le _ _).trans ?_
    have H:=add_le_add hM hD
    change _≤_ at H
    exact H.trans (by ring_nf;exact le_rfl)
  have EE:∀ᵐa∂μ,((M+D) a)^2=(actualOrderRank S a T:ℝ)^2:=by filter_upwards [E] with a e;rw [e]
  rw [←integral_congr_ae EE,←Lp2_normSq_integral]
  have H:=(sq_le_sq₀ (norm_nonneg (M+D)) (show 0≤(Real.sqrt C+3*Real.sqrt (2*rankDualEnergyConstant_general S p δ L/δ)+Real.sqrt (4*rankDualEnergyConstant_general S p δ L/δ))*Real.sqrt (T:ℝ) by positivity)).mpr hNorm
  simpa only [mul_pow,Real.sq_sqrt (NNReal.coe_nonneg T)] using H
#print axioms actualOrderRank_diffusiveMoment_general
end
end ASEP1D
