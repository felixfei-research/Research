import ASEP1DHeightMovingIntegralL2
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
theorem heightTwoProcess_L2 {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (ρ:ℝ) (hρ:0≤ρ)
    (f g:Ω→ℝ) (hf:MemLp f 2 μ) (hg:MemLp g 2 μ) (A B:ℝ)
    (hA:ρ*(∫a,(f a)^2∂μ)≤A) (hB:ρ*(∫a,(g a)^2∂μ)≤B):
    ρ*(∫a,(f a+g a)^2∂μ)≤2*(A+B):=by
  have hfi:Integrable (fun a=>(f a)^2) μ:=(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hgi:Integrable (fun a=>(g a)^2) μ:=(memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have hFG:=hf.add hg
  have hFGi:Integrable (fun a=>(f a+g a)^2) μ:=(memLp_two_iff_integrable_sq hFG.aestronglyMeasurable).mp hFG
  have H:(∫a,(f a+g a)^2∂μ)≤∫a,2*((f a)^2+(g a)^2)∂μ:=by
    apply integral_mono hFGi ((hfi.add hgi).const_mul 2)
    intro a
    change (f a+g a)^2≤2*((f a)^2+(g a)^2)
    nlinarith [sq_nonneg (f a-g a)]
  rw [integral_const_mul,integral_add hfi hgi] at H
  have HH:=mul_le_mul_of_nonneg_left H hρ
  linarith
theorem heightMovingPair_terminalL2 (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (K:ℤ) (hK:1≤K) (hZ:∀z∈S,|z|≤K):
    ∃C:ℝ,0<C∧∀(N ell:ℕ) (hN:0<N) (hell:0<ell) (y c:ℝ) (T:NNReal) (z:ℤ) (hz:z≠0) (hzell:|z|≤(ell:ℤ)),
      ρ*(∫a,(heightMovingPairIntegral S ρ N y c T z a T)^2∂pathLaw S ρ hρ hρ1 p hp)≤
        2*(C*(T:ℝ)*(ρ*(1-ρ))^2*(ell:ℝ)^2/(N:ℝ)+(T:ℝ)^2*heightBlockAverageVarianceBound ρ N ell):=by
  obtain ⟨C,hC,H⟩:=heightMovingBlockCentered_terminalL2 S hS hSym ρ hρ hρ1 p hp hpos hgen K hK hZ
  refine ⟨C,hC,?_⟩
  intro N ell hN hell y c T z hz hzell
  let F:=fun a=>∫v in 0..(T:ℝ),(heightMovingBlockCentered ρ hρ hρ1 N ell y c T z v.toNNReal).1 (actualLabOccupation S a v.toNNReal)
  let G:=fun a=>∫v in 0..(T:ℝ),(heightMovingBlockAverage ρ hρ hρ1 N ell y c T v.toNNReal).1 (actualLabOccupation S a v.toNNReal)
  have hf:=heightCenteredBlock_integral_memLp S ρ hρ hρ1 p hp N ell hN hell y c T z
  obtain ⟨B,hB⟩:=heightMovingBlockAverage_bound ρ hρ hρ1 N ell y c T
  have hg:=heightMovingIntegral_memLp S ρ hρ hρ1 p hp T
    (fun v η=>(heightMovingBlockAverage ρ hρ hρ1 N ell y c T v.toNNReal).1 η)
    (heightMovingBlockAverage_measurable ρ hρ hρ1 N ell y c T) B (fun v η=>hB _ η)
  have H1:=H N ell hN hell y c T z hz hzell
  have H2:=heightMovingBlockAverage_terminalL2 S hS hSym ρ hρ hρ1 p hp hpos N ell hN hell y c T
  have HH:=heightTwoProcess_L2 (pathLaw S ρ hρ hρ1 p hp) ρ hρ.le F G hf hg _ _ H1 H2
  have he:∀a,heightMovingPairIntegral S ρ N y c T z a T=F a+G a:=
    fun a=>heightMovingPair_integralDecompose S ρ hρ hρ1 N ell hN hell y c T T z a
  simp_rw [he]
  exact HH
#print axioms heightMovingPair_terminalL2
end
end ASEP1D
