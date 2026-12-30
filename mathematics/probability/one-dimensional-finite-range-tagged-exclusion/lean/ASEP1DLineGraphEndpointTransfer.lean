import ASEP1DLineIntegralLinear
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem lineObservedPullback_cylinderAE (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (F:LineCylinderSpace) (T:NNReal):
    ∀ᵐω∂pathLaw S ρ hρ hρ1 p hp,lineObservedPullback m S hS ρ hρ hρ1 p hp hpos T (lineCylinderToLp ρ hρ hρ1 F) ω=F.1 (lineObserved m S ω T):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let H:=lineObservedPullback m S hS ρ hρ hρ1 p hp hpos T
  let f:=lineCylinderToLp ρ hρ hρ1 F
  have h2:((H f):_→ℝ)=ᵐ[μ](fun a=>f (lineObserved m S a T)):=Lp.coeFn_compMeasurePreserving f (lineObservedMP m S hS ρ hρ hρ1 p hp hpos T)
  have h3:(fun a=>f (lineObserved m S a T))=ᵐ[μ](fun a=>F.1 (lineObserved m S a T)):=
    (MemLp.coeFn_toLp (lineCylinder_memLp ρ hρ hρ1 F)).comp_tendsto (lineObservedMP m S hS ρ hρ hρ1 p hp hpos T).quasiMeasurePreserving.tendsto_ae
  exact h2.trans h3
theorem lineDynkinL2_cylinderEndpoint (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (T:NNReal):
    lineDynkinL2 m S hS ρ hρ hρ1 p hp L hL hZ F T=
      lineObservedPullback m S hS ρ hρ hρ1 p hp hpos T (lineCylinderToLp ρ hρ hρ1 F)-
      lineObservedPullback m S hS ρ hρ hρ1 p hp hpos 0 (lineCylinderToLp ρ hρ hρ1 F)-
      lineCylinderIntegralL2 m S ρ hρ hρ1 p hp (lineGeneratorLinear m S hS p hp L hL hZ F) T:=by
  let U:=lineObservedPullback m S hS ρ hρ hρ1 p hp hpos T (lineCylinderToLp ρ hρ hρ1 F)
  let V:=lineObservedPullback m S hS ρ hρ hρ1 p hp hpos 0 (lineCylinderToLp ρ hρ hρ1 F)
  let I:=lineCylinderIntegralL2 m S ρ hρ hρ1 p hp (lineGeneratorLinear m S hS p hp L hL hZ F) T
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (lineDynkinIncrement_memLp m S hS ρ hρ hρ1 p hp L hL hZ F 0 T),lineObservedPullback_cylinderAE m S hS ρ hρ hρ1 p hp hpos F T,lineObservedPullback_cylinderAE m S hS ρ hρ hρ1 p hp hpos F 0,MemLp.coeFn_toLp (lineCylinderIntegral_memLp m S ρ hρ hρ1 p hp (lineGeneratorLinear m S hS p hp L hL hZ F) T),Lp.coeFn_sub U V,Lp.coeFn_sub (U-V) I] with ω h1 h2 h3 h4 h5 h6
  change lineDynkinL2 m S hS ρ hρ hρ1 p hp L hL hZ F T ω=_ at h1
  change I ω=_ at h4
  change U ω=_ at h2
  change V ω=_ at h3
  change lineDynkinL2 m S hS ρ hρ hρ1 p hp L hL hZ F T ω=(U-V-I) ω
  rw [h1,h6,Pi.sub_apply,h5,Pi.sub_apply,h2,h3,h4]
  simp [lineDynkinIncrement,lineCylinderIntegral]
theorem lineGraphEndpoint_factorization (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (T:NNReal):
    ∃K:LineJumpL2 ρ hρ hρ1 S→L[ℝ]LinePathL2 S ρ hρ hρ1 p hp,
    ∃I:LineL2 ρ hρ hρ1→L[ℝ]LinePathL2 S ρ hρ hρ1 p hp,
    ∀F:ℕ→LineCylinderSpace,∀u v:LineL2 ρ hρ hρ1,∀j:LineJumpL2 ρ hρ hρ1 S,
      Tendsto (fun n=>(lineCylinderToLp ρ hρ hρ1 (F n),lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L hL hZ (F n)))) atTop (𝓝 (u,v))→
      Tendsto (fun n=>lineJumpVector m ρ hρ hρ1 S hS p L hZ (F n)) atTop (𝓝 j)→
      lineObservedPullback m S hS ρ hρ hρ1 p hp hpos T u-lineObservedPullback m S hS ρ hρ hρ1 p hp hpos 0 u=K j+I v:=by
  obtain ⟨K,hK⟩:=lineDynkinArrow_transfer m S hS ρ hρ hρ1 p hp hpos L hL hZ T
  obtain ⟨I,hI⟩:=lineCylinderIntegral_transfer m S hS ρ hρ hρ1 p hp hpos T
  refine ⟨K,I,?_⟩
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
  unfold f g P Q
  rw [hK,hI,lineDynkinL2_cylinderEndpoint m S hS ρ hρ hρ1 p hp hpos L hL hZ (F n) T]
  abel
#print axioms lineObservedPullback_cylinderAE
#print axioms lineDynkinL2_cylinderEndpoint
#print axioms lineGraphEndpoint_factorization
end
end ASEP1D
