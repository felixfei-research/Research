import ASEP1DHeightBlockAverage
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
def heightBlockAverageVarianceBound (ρ:ℝ) (N ell:ℕ):ℝ:=
  2*(ρ*(1-ρ))^2/((2*(ell:ℝ)+1)*(2*(ell:ℝ)))*(4*(ell:ℝ)+1)/N
theorem heightMovingBlockAverage_variance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (N ell:ℕ) (hN:0<N) (hell:0<ell) (y c:ℝ) (T t:NNReal):
    (∫η,(heightMovingBlockAverage ρ hρ hρ1 N ell y c T t).1 η^2∂palmMeasure ρ hρ hρ1)≤heightBlockAverageVarianceBound ρ N ell:=by
  rw [←lineCylinderLp_normSq]
  unfold heightMovingBlockAverage
  have H:=labWeightedBlockAverage_variance ρ hρ hρ1 (heightAffineClipBox N y c T) (heightBlock ell)
    (heightBoxWeight N (heightAffineClip y c T t)) (2*ell+1) (4*ell+1) (by omega)
    (fun x hx=>le_of_eq (heightBlock_card ell x).symm) (fun x hx=>heightBlock_overlap ell _ x)
  apply H.trans
  have HH:=heightMovingBoxWeight_squareMass N hN y c T t
  have He:(2:ℝ)≤(2*ell+1:ℕ):=by exact_mod_cast (show 2≤2*ell+1 by omega)
  have HK:0≤2*(ρ*(1-ρ))^2/(((2*ell+1:ℕ):ℝ)*(((2*ell+1:ℕ):ℝ)-1))*((4*ell+1:ℕ):ℝ):=by
    exact mul_nonneg (div_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))) (Nat.cast_nonneg _)
  have HJ:=mul_le_mul_of_nonneg_left HH HK
  unfold heightBlockAverageVarianceBound
  convert HJ using 1 <;> push_cast <;> ring_nf
theorem heightMovingBlockAverage_maximal (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (N ell:ℕ) (hN:0<N) (hell:0<ell) (y c:ℝ) (T:NNReal) (ε:ℝ) (hε:0<ε):
    ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp)
      {a|∃t:NNReal,t≤T∧ε < |∫v in 0..(t:ℝ),(heightMovingBlockAverage ρ hρ hρ1 N ell y c T v.toNNReal).1 (actualLabOccupation S a v.toNNReal)|}≤
      ENNReal.ofReal ((T:ℝ)^2*heightBlockAverageVarianceBound ρ N ell/ε^2):=by
  obtain ⟨C,hC⟩:=heightMovingBlockAverage_bound ρ hρ hρ1 N ell y c T
  exact particleLab_movingCrudeMaximal S hS hSym ρ hρ hρ1 p hp hpos T
    (fun v η=>(heightMovingBlockAverage ρ hρ hρ1 N ell y c T v.toNNReal).1 η)
    (heightMovingBlockAverage_measurable ρ hρ hρ1 N ell y c T) C _
    (fun v η=>hC _ η) (fun v=>heightMovingBlockAverage_variance ρ hρ hρ1 N ell hN hell y c T v.toNNReal) ε hε
theorem heightMovingBlockAverage_terminalL2 (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (N ell:ℕ) (hN:0<N) (hell:0<ell) (y c:ℝ) (T:NNReal):
    ρ*(∫a,(∫v in 0..(T:ℝ),(heightMovingBlockAverage ρ hρ hρ1 N ell y c T v.toNNReal).1 (actualLabOccupation S a v.toNNReal))^2∂pathLaw S ρ hρ hρ1 p hp)≤
      (T:ℝ)^2*heightBlockAverageVarianceBound ρ N ell:=by
  obtain ⟨C,hC⟩:=heightMovingBlockAverage_bound ρ hρ hρ1 N ell y c T
  exact particleLab_movingTerminalL2 S hS hSym ρ hρ hρ1 p hp hpos T
    (fun v η=>(heightMovingBlockAverage ρ hρ hρ1 N ell y c T v.toNNReal).1 η)
    (heightMovingBlockAverage_measurable ρ hρ hρ1 N ell y c T) C _
    (fun v η=>hC _ η) (fun v=>heightMovingBlockAverage_variance ρ hρ hρ1 N ell hN hell y c T v.toNNReal)
#print axioms heightMovingBlockAverage_variance
#print axioms heightMovingBlockAverage_maximal
#print axioms heightMovingBlockAverage_terminalL2
end
end ASEP1D
