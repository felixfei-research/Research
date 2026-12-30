import ASEP1DRankStepErrorMesh
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem actualRankStepErrorMesh_L1 (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s t:NNReal) (hst:s<t):
    Tendsto (fun n=>eLpNorm (actualRankStepErrorMesh S p s t n) 1 (pathLaw S ρ hρ hρ1 p hp)) atTop (𝓝 0):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let V:=fun a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)=>(actualRankJumpWeight S a s t abs:ℝ)
  let A:=rankValidAbsMeshSum S p s t
  let E:=actualRankStepErrorMesh S p s t
  have hV:=actualRankVariation_L2 S hS ρ hρ hρ1 p hp hpos s t hst
  have hVI:Integrable (fun a=>(V a)^2) μ:=(memLp_two_iff_integrable_sq hV.aestronglyMeasurable).mp hV
  have hAI:∀n,Integrable (fun a=>(A n a)^2) μ:=rankValidAbsMeshSum_sq_integrable S ρ hρ hρ1 p hp s t
  have hNI:∀n,Integrable (fun a=>2*(V a)^2+2*(A n a)^2) μ:=fun n=>(hVI.const_mul 2).add ((hAI n).const_mul 2)
  have hB:=actualRankStepErrorMesh_boundAE S hS ρ hρ hρ1 p hp s t hst.le
  have hN:∀n,∀ᵐa∂μ,(E n a)^2≤2*(V a)^2+2*(A n a)^2:=by
    intro n
    filter_upwards [hB] with a ha
    have h:=ha n
    change |E n a|≤V a+A n a at h
    have H:=sq_le_sq' ((neg_le_neg h).trans (neg_abs_le _)) ((le_abs_self _).trans h)
    nlinarith [sq_nonneg (V a-A n a)]
  have hI:∀n,Integrable (fun a=>(E n a)^2) μ:=by
    intro n
    apply (hNI n).mono' ((actualRankStepErrorMesh_measurable S p s t n).pow_const 2).aestronglyMeasurable
    filter_upwards [hN n] with a ha
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact ha
  let K:=2*(∫a,(V a)^2 ∂μ)+2*(rankStepBound S*rankMeshUniformMoment S p s t+(rankMeshUniformMoment S p s t)^2)
  have hKbound:∀n,(∫a,(E n a)^2 ∂μ)≤K:=by
    intro n
    apply (integral_mono_ae (hI n) (hNI n) (hN n)).trans
    rw [integral_add (hVI.const_mul 2) ((hAI n).const_mul 2),integral_const_mul,integral_const_mul]
    unfold K
    gcongr
    exact rankValidAbsMeshSum_uniformSquare S ρ hρ hρ1 p hp hpos s t hst n
  have hK:0≤K:=(integral_nonneg fun _=>sq_nonneg (E 0 _)).trans (hKbound 0)
  have H:=uniformSquare_eventuallyL1 μ E (fun _=>0) (actualRankStepErrorMesh_measurable S p s t) hI K hK hKbound (actualRankStepErrorMesh_eventuallyZero S hS ρ hρ hρ1 p hp s t hst.le)
  change Tendsto (fun n=>eLpNorm (E n) 1 μ) atTop (𝓝 0)
  exact H.2.congr (fun n=>by rw [show (fun _ : ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)=> (0:ℝ))=0 from rfl,sub_zero])
#print axioms actualRankStepErrorMesh_L1
end
end ASEP1D
