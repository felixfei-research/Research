import ASEP1DRankDriftDiffusiveNorm
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem Lp2_normSq_integral {α:Type*} [MeasurableSpace α] (μ:Measure α) (u:Lp ℝ 2 μ):
    ‖u‖^2=∫a,(u a)^2∂μ:=by rw [←real_inner_self_eq_norm_sq,L2.inner_def];simp [pow_two]
theorem actualRankMartingale_terminalMomentBound (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (T:NNReal):
    (∫a,(actualRankMartingale S p hp T a)^2∂pathLaw S ρ hρ hρ1 p hp)≤rankSquareCoefficientBound S p*(T:ℝ):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have H:=actualRankMartingaleSquareIncrement_energy S hS ρ hρ hρ1 p hp hpos 0 T (zero_le _) Set.univ MeasurableSet.univ
  rw [setIntegral_univ,setIntegral_univ,setIntegral_univ] at H
  have E:(∫a,(actualRankMartingale S p hp 0 a)^2∂μ)=0:=by
    have he:∀ᵐa∂μ,(actualRankMartingale S p hp 0 a)^2=0:=by
      filter_upwards [actualRankMartingale_exactAllAE S hS ρ hρ hρ1 p hp] with a ha
      rw [ha 0]
      simp [actualRankDriftIntegral]
    rw [integral_congr_ae he,integral_zero]
  change _-(∫a,(actualRankMartingale S p hp 0 a)^2∂μ)=_ at H
  rw [E,sub_zero] at H
  rw [H]
  have hB:=norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun a=>actualRankSquareCoefficientIntegral S p a 0 T) (C:=rankSquareCoefficientBound S p*(T:ℝ)) (Eventually.of_forall fun a=>by
    rw [Real.norm_eq_abs]
    simpa [abs_of_nonneg (NNReal.coe_nonneg T)] using actualRankSquareCoefficientIntegral_bound S p hp a 0 T)
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs,Measure.real] using hB)
theorem actualOrderRank_diffusiveMoment (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hS:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (hS0:0∉S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (hpos:0<∑z∈S,p z)
    (T:NNReal) (hT:0<T):
    (∫a,(actualOrderRank S a T:ℝ)^2∂pathLaw S ρ hρ hρ1 p hp)≤
      (Real.sqrt (rankSquareCoefficientBound S p)+3*Real.sqrt (2*rankDualEnergyConstant S p L/δ)+Real.sqrt (4*rankDualEnergyConstant S p L/δ))^2*(T:ℝ):=by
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
  have hD:=actualRankDrift_diffusiveNorm ρ hρ hρ1 S p hp δ hδ hS hP hS0 L hL hZ hpos T hT
  have E:∀ᵐa∂μ,(M+D) a=(actualOrderRank S a T:ℝ):=by
    filter_upwards [Lp.coeFn_add M D,MemLp.coeFn_toLp (actualRankMartingale_squareIntegrable S hS0 ρ hρ hρ1 p hp hpos T),MemLp.coeFn_toLp (lineCylinderIntegral_memLp true S ρ hρ hρ1 p hp F T),actualRankMartingale_exactAllAE S hS0 ρ hρ hρ1 p hp,actualOrderRank_initial S ρ hρ hρ1 p hp] with a e1 e2 e3 e4 e5
    change D a=_ at e3
    rw [e1,Pi.add_apply,e2,e3,e4 T,e5,sub_zero]
    change (↑(actualOrderRank S a T):ℝ)-actualRankDriftIntegral S p a 0 T+actualRankDriftIntegral S p a 0 T=_
    ring
  have hNorm:‖M+D‖≤(Real.sqrt C+3*Real.sqrt (2*rankDualEnergyConstant S p L/δ)+Real.sqrt (4*rankDualEnergyConstant S p L/δ))*Real.sqrt (T:ℝ):=by
    refine (norm_add_le _ _).trans ?_
    have H:=add_le_add hM hD
    change _≤_ at H
    exact H.trans (by ring_nf;exact le_rfl)
  have EE:∀ᵐa∂μ,((M+D) a)^2=(actualOrderRank S a T:ℝ)^2:=by filter_upwards [E] with a e;rw [e]
  rw [←integral_congr_ae EE,←Lp2_normSq_integral]
  have H:=(sq_le_sq₀ (norm_nonneg (M+D)) (show 0≤(Real.sqrt C+3*Real.sqrt (2*rankDualEnergyConstant S p L/δ)+Real.sqrt (4*rankDualEnergyConstant S p L/δ))*Real.sqrt (T:ℝ) by positivity)).mpr hNorm
  simpa only [mul_pow,Real.sq_sqrt (NNReal.coe_nonneg T)] using H
#print axioms Lp2_normSq_integral
#print axioms actualRankMartingale_terminalMomentBound
#print axioms actualOrderRank_diffusiveMoment
end
end ASEP1D
