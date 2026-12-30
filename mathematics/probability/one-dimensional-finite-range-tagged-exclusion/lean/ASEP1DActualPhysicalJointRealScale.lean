import ASEP1DActualPhysicalRealEndpoint
import ASEP1DActualPhysicalJointAllIncrements
import ASEPGenericEndpointCharacteristicTransfer
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem actualPhysical_jointRealScale (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (hm:(∑z∈S,p z*(z:ℝ))≠0):
    ∃σ:ℝ,0≤σ∧∀M:ℕ,∀k:ℕ→ℝ,∀w:ℕ→NNReal,
      let T:=fun i=>∑j∈Finset.range i,w j
      Tendsto (fun r:ℝ=>∫ω,asepCharacteristicPhase (r⁻¹*(∑i∈Finset.range M,k i*
        (actualPhysicalCentered S ρ p ω ((r^2).toNNReal*T (i+1))-actualPhysicalCentered S ρ p ω ((r^2).toNNReal*T i))))∂pathLaw S ρ hρ hρ1 p hp)
      atTop (𝓝 (Real.exp (-(∑i∈Finset.range M,(w i:ℝ)*(k i)^2*(σ+ρ*(1-ρ)*|taggedVelocity S ρ p-heightCharacteristic S ρ p|))/2):ℂ)):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  obtain ⟨σ,hσ,H⟩:=actualPhysical_jointAllIncrements ρ hρ hρ1 S p hp hS hsym L hL hZ hpos hgen hm
  obtain ⟨hP,hQ,h0,hE⟩:=actualPhysicalTerminalL2Data ρ hρ hρ1 S p hp hS hsym L hL hZ hpos hgen hm
  refine ⟨σ,hσ,?_⟩
  intro M k w T
  let F:=fun r:ℝ=>fun i ω=>r⁻¹*actualPhysicalCentered S ρ p ω ((r^2).toNNReal*T i)
  let X:=fun r:ℝ=>fun i ω=>(⌊r⌋₊:ℝ)⁻¹*actualPhysicalCentered S ρ p ω (((⌊r⌋₊^2:ℕ):NNReal)*T i)
  let Z:=fun (_:ℝ) (_:ℕ) (_:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))=>(0:ℝ)
  have hF:∀r i,MemLp (F r i) 2 μ:=fun r i=>(hP _).const_mul _
  have hX:∀r i,MemLp (X r i) 2 μ:=fun r i=>(hP _).const_mul _
  have hZ0:∀r i,MemLp (Z r i) 2 μ:=fun _ _=>memLp_const _
  have hL':∀i,Tendsto (fun r=>∫ω,|F r i ω-X r i ω|∂μ) atTop (𝓝 0):=fun i=>actualPhysical_realEndpointL1 ρ hρ hρ1 S p hp hS hsym L hL hZ hpos hgen hm (T i)
  have h0':∀i:ℕ,Tendsto (fun r:ℝ=>∫ω,|Z r i ω-Z r i ω|∂μ) atTop (𝓝 0):=by intro i;simpa [Z] using (tendsto_const_nhds:Tendsto (fun _:ℝ=>(0:ℝ)) atTop (𝓝 0))
  have J:=asepGenericEndpointCharacteristicTransfer μ atTop F Z X Z hF hZ0 hX hZ0 hL' h0' M k (fun _=>0)
  let f:=fun (V:ℝ→ℕ→ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ) r ω=>∑i∈Finset.range M,k i*(V r (i+1) ω-V r i ω)
  have J':Tendsto (fun r=>‖(∫ω,asepCharacteristicPhase (f F r ω)∂μ)-(∫ω,asepCharacteristicPhase (f X r ω)∂μ)‖) atTop (𝓝 0):=by simpa [f] using J
  have hFsum(r:ℝ)(ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
      f F r ω=r⁻¹*(∑i∈Finset.range M,k i*(actualPhysicalCentered S ρ p ω ((r^2).toNNReal*T (i+1))-actualPhysicalCentered S ρ p ω ((r^2).toNNReal*T i))) :=by
    unfold f F
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi;ring
  have hXsum(r:ℝ)(ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
      f X r ω=(⌊r⌋₊:ℝ)⁻¹*(∑i∈Finset.range M,k i*(actualPhysicalCentered S ρ p ω (((⌊r⌋₊^2:ℕ):NNReal)*T (i+1))-actualPhysicalCentered S ρ p ω (((⌊r⌋₊^2:ℕ):NNReal)*T i))) :=by
    unfold f X
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi;ring
  have hI:=(H M k w).comp (show Tendsto (fun r:ℝ=>⌊r⌋₊) atTop atTop from tendsto_nat_floor_atTop)
  have hJ:Tendsto (fun r=>((∫ω,asepCharacteristicPhase (f F r ω)∂μ)-(∫ω,asepCharacteristicPhase (f X r ω)∂μ))) atTop (𝓝 0):=tendsto_zero_iff_norm_tendsto_zero.mpr J'
  have hI':Tendsto (fun r=>∫ω,asepCharacteristicPhase (f X r ω)∂μ) atTop (𝓝 (Real.exp (-(∑i∈Finset.range M,(w i:ℝ)*(k i)^2*(σ+ρ*(1-ρ)*|taggedVelocity S ρ p-heightCharacteristic S ρ p|))/2):ℂ)):=by simpa only [hXsum] using hI
  simpa only [sub_add_cancel,zero_add,hFsum] using hJ.add hI'
#print axioms actualPhysical_jointRealScale
end
end ASEP1D
