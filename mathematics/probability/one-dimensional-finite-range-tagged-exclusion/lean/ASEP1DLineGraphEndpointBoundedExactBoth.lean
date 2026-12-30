import ASEP1DLineGraphEndpointTransfer
import ASEP1DGenericHilbertTransferBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem lineGraphEndpoint_boundedFactorizationExactBoth (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (T:NNReal):
    ∃K:LineJumpL2 ρ hρ hρ1 S→L[ℝ]LinePathL2 S ρ hρ hρ1 p hp,
    ∃I:LineL2 ρ hρ hρ1→L[ℝ]LinePathL2 S ρ hρ hρ1 p hp,
    (∀j,‖K j‖≤Real.sqrt (T:ℝ)*‖j‖)∧(∀v,‖I v‖≤(T:ℝ)*‖v‖)∧
    (∀F:LineCylinderSpace,K (lineJumpVector m ρ hρ hρ1 S hS p L hZ F)=lineDynkinL2 m S hS ρ hρ hρ1 p hp L hL hZ F T)∧
    (∀F:LineCylinderSpace,I (lineCylinderToLp ρ hρ hρ1 F)=lineCylinderIntegralL2 m S ρ hρ hρ1 p hp F T)∧
    ∀F:ℕ→LineCylinderSpace,∀u v:LineL2 ρ hρ hρ1,∀j:LineJumpL2 ρ hρ hρ1 S,
      Tendsto (fun n=>(lineCylinderToLp ρ hρ hρ1 (F n),lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L hL hZ (F n)))) atTop (𝓝 (u,v))→
      Tendsto (fun n=>lineJumpVector m ρ hρ hρ1 S hS p L hZ (F n)) atTop (𝓝 j)→
      lineObservedPullback m S hS ρ hρ hρ1 p hp hpos T u-lineObservedPullback m S hS ρ hρ hρ1 p hp hpos 0 u=K j+I v:=by
  let A:=lineJumpLinear m ρ hρ hρ1 S hS p L hZ
  let B:=lineDynkinLinear m S hS ρ hρ hρ1 p hp L hL hZ T
  have h(F:LineCylinderSpace):‖B F‖≤Real.sqrt (T:ℝ)*‖A F‖:=by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    change ‖lineDynkinL2 m S hS ρ hρ hρ1 p hp L hL hZ F T‖^2≤(Real.sqrt (T:ℝ)*‖lineJumpVector m ρ hρ hρ1 S hS p L hZ F‖)^2
    rw [lineDynkinL2_normSq m S hS ρ hρ hρ1 p hp hpos L hL hZ F T,mul_pow,Real.sq_sqrt (NNReal.coe_nonneg T)]
  obtain ⟨K,hK,hKB⟩:=hilbertRangeFactorization_bound A B _ (Real.sqrt_nonneg _) h
  obtain ⟨I,hI,hIB⟩:=hilbertRangeFactorization_bound (lineCylinderToLp ρ hρ hρ1) (lineCylinderIntegralLinear m S ρ hρ hρ1 p hp T) (T:ℝ) (NNReal.coe_nonneg T) (fun F=>lineCylinderIntegralL2_bound m S hS ρ hρ hρ1 p hp hpos F T)
  refine ⟨K,I,hKB,hIB,hK,hI,?_⟩
  intro F u v j hF hj
  let f:=fun n=>lineCylinderToLp ρ hρ hρ1 (F n)
  let g:=fun n=>lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L hL hZ (F n))
  let P:=lineObservedPullback m S hS ρ hρ hρ1 p hp hpos T
  let Q:=lineObservedPullback m S hS ρ hρ hρ1 p hp hpos 0
  have hu:Tendsto f atTop (𝓝 u):=continuous_fst.continuousAt.tendsto.comp hF
  have hv:Tendsto g atTop (𝓝 v):=continuous_snd.continuousAt.tendsto.comp hF
  have h1:Tendsto (fun n=>P (f n)-Q (f n)) atTop (𝓝 (P u-Q u)):=(P.continuous.continuousAt.tendsto.comp hu).sub (Q.continuous.continuousAt.tendsto.comp hu)
  have h2:Tendsto (fun n=>K (lineJumpVector m ρ hρ hρ1 S hS p L hZ (F n))+I (g n)) atTop (𝓝 (K j+I v)):=(K.continuous.continuousAt.tendsto.comp hj).add (I.continuous.continuousAt.tendsto.comp hv)
  apply tendsto_nhds_unique h1
  convert h2 using 1
  funext n
  have e1:K (lineJumpVector m ρ hρ hρ1 S hS p L hZ (F n))=lineDynkinL2 m S hS ρ hρ hρ1 p hp L hL hZ (F n) T:=hK (F n)
  have e2:I (g n)=lineCylinderIntegralL2 m S ρ hρ hρ1 p hp (lineGeneratorLinear m S hS p hp L hL hZ (F n)) T:=hI _
  rw [e1,e2,lineDynkinL2_cylinderEndpoint m S hS ρ hρ hρ1 p hp hpos L hL hZ (F n) T]
  abel
#print axioms lineGraphEndpoint_boundedFactorizationExactBoth
end
end ASEP1D
