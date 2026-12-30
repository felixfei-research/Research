import ASEP1DActualRankJumpSquareCompensation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem actualRankStepSquareMesh_integral_limit (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s t:NNReal) (hst:s<t) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))):
    Tendsto (fun n=>∫a in B,actualRankSquareMeshSum S s t n a∂pathLaw S ρ hρ hρ1 p hp) atTop
      (𝓝 (∫a in B,(actualRankJumpWeight S a s t (fun x=>x^2):ℝ)∂pathLaw S ρ hρ hρ1 p hp)):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let g:=fun a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)=>(actualRankJumpWeight S a s t (fun x=>x^2):ℝ)
  have H:=actualRankJumpSquare_meshL1 S hS ρ hρ hρ1 p hp hpos s t hst
  have hI:Integrable g μ:=H.1.integrable (by norm_num)
  have H0: Tendsto (fun n=>(eLpNorm (actualRankSquareMeshSum S s t n-g) 1 μ).toReal) atTop (𝓝 0):=by
    have H1:=(ENNReal.tendsto_toReal (a:=0) (by norm_num)).comp H.2
    simpa only [Function.comp_apply,ENNReal.toReal_zero] using H1
  rw [Metric.tendsto_nhds] at H0 ⊢
  intro ε hε
  filter_upwards [H0 ε hε] with n hn
  rw [Real.dist_eq,sub_zero] at hn
  rw [Real.dist_eq]
  exact (integral_set_difference_le_L1 μ (actualRankSquareMeshSum S s t n) g (actualRankSquareMeshSum_integrable S ρ hρ hρ1 p hp s t n) hI B).trans_lt ((le_abs_self _).trans_lt hn)
#print axioms actualRankStepSquareMesh_integral_limit
end
end ASEP1D
