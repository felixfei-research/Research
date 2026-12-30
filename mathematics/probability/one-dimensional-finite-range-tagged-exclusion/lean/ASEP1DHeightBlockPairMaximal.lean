import ASEP1DHeightBlockPair
import ASEP1DHeightTwoProcessMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem heightMovingPair_maximal (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (K:ℤ) (hK:1≤K) (hZ:∀z∈S,|z|≤K):
    ∃C:ℝ,0<C∧∀(N ell:ℕ) (hN:0<N) (hell:0<ell) (y c:ℝ) (T:NNReal) (z:ℤ) (hz:z≠0) (hzell:|z|≤(ell:ℤ)) (ε:ℝ) (hε:0<ε),
      ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp)
      {a|∃t:NNReal,t≤T∧ε < |∫v in 0..(t:ℝ),heightMovingPair ρ N y c T z v.toNNReal (actualLabOccupation S a v.toNNReal)|}≤
        ENNReal.ofReal (4*(C*(T:ℝ)*(ρ*(1-ρ))^2*(ell:ℝ)^2/(N:ℝ)+(T:ℝ)^2*heightBlockAverageVarianceBound ρ N ell)/ε^2):=by
  obtain ⟨C,hC,H⟩:=heightMovingBlockCentered_maximal S hS hSym ρ hρ hρ1 p hp hpos hgen K hK hZ
  refine ⟨C,hC,?_⟩
  intro N ell hN hell y c T z hz hzell ε hε
  let F:=fun a (t:NNReal)=>∫v in 0..(t:ℝ),(heightMovingBlockCentered ρ hρ hρ1 N ell y c T z v.toNNReal).1 (actualLabOccupation S a v.toNNReal)
  let G:=fun a (t:NNReal)=>∫v in 0..(t:ℝ),(heightMovingBlockAverage ρ hρ hρ1 N ell y c T v.toNNReal).1 (actualLabOccupation S a v.toNNReal)
  have H1:=H N ell hN hell y c T z hz hzell (ε/2) (by positivity)
  have H2:=heightMovingBlockAverage_maximal S hS hSym ρ hρ hρ1 p hp hpos N ell hN hell y c T (ε/2) (by positivity)
  let A:=C*(T:ℝ)*(ρ*(1-ρ))^2*(ell:ℝ)^2/(N:ℝ)/(ε/2)^2
  let B:=(T:ℝ)^2*heightBlockAverageVarianceBound ρ N ell/(ε/2)^2
  have hA:0≤A:=by unfold A;positivity
  have hB:0≤B:=by unfold B heightBlockAverageVarianceBound;positivity
  have HH:=heightTwoProcess_maximal (pathLaw S ρ hρ hρ1 p hp) ρ hρ.le F G T ε A B hε hA hB H1 H2
  have he:∀a (t:NNReal),(∫v in 0..(t:ℝ),heightMovingPair ρ N y c T z v.toNNReal (actualLabOccupation S a v.toNNReal))=F a t+G a t:=
    fun a t=>heightMovingPair_integralDecompose S ρ hρ hρ1 N ell hN hell y c T t z a
  simp_rw [he]
  apply HH.trans
  apply ENNReal.ofReal_le_ofReal
  unfold A B
  ring_nf
  exact le_rfl
#print axioms heightMovingPair_maximal
end
end ASEP1D
