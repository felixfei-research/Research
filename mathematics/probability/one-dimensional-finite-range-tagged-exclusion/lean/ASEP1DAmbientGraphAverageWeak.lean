import ASEP1DAmbientGraphGradientShift
import ASEP1DGenericHilbertTransferBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2400000
def ambientArrowShiftOnLp (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (k:ℤ):LineJumpL2 ρ hρ hρ1 S→L[ℝ]LineJumpL2 ρ hρ hρ1 S:=
  (arrowProductEmbedding ρ hρ hρ1 S).toContinuousLinearMap.adjoint.comp
    ((arrowProductShiftHilbert ρ hρ hρ1 S k).toContinuousLinearMap.comp (arrowProductEmbedding ρ hρ hρ1 S).toContinuousLinearMap)
theorem ambientGraphGradient_shiftOnLp (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (L:ℤ) (hZ:∀z∈S,|z|≤L)
    (k:ℤ) (F G:ℕ→LineCylinderSpace) (u:LineL2 ρ hρ hρ1) (j j':LineJumpL2 ρ hρ hρ1 S)
    (hF:Tendsto (fun n=>lineCylinderToLp ρ hρ hρ1 (F n)) atTop (𝓝 u))
    (hG:Tendsto (fun n=>lineCylinderToLp ρ hρ hρ1 (G n)) atTop (𝓝 (orderRerootHilbert ρ hρ hρ1 k u)))
    (hJ:Tendsto (fun n=>lineJumpVector false ρ hρ hρ1 S hS p L hZ (F n)) atTop (𝓝 j))
    (hJ':Tendsto (fun n=>lineJumpVector false ρ hρ hρ1 S hS p L hZ (G n)) atTop (𝓝 j')):
    j'=ambientArrowShiftOnLp ρ hρ hρ1 S k j:=by
  have H:=ambientGraphGradient_shift ρ hρ hρ1 S hS p L hZ k F G u j j' hF hG hJ hJ'
  have E:=congrArg (arrowProductEmbedding ρ hρ hρ1 S).toContinuousLinearMap.adjoint H
  rw [linearIsometry_adjoint_leftInverse] at E
  exact E
def ambientArrowAverageOnLp (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (n:ℕ):LineJumpL2 ρ hρ hρ1 S→L[ℝ]LineJumpL2 ρ hρ hρ1 S:=
  ((n:ℝ)+1)⁻¹•∑k∈Finset.range (n+1),ambientArrowShiftOnLp ρ hρ hρ1 S (k:ℤ)
theorem ambientArrowAverageOnLp_tendstoZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (j:LineJumpL2 ρ hρ hρ1 S):
    Tendsto (fun n=>ambientArrowAverageOnLp ρ hρ hρ1 S n j) atTop (𝓝 0):=by
  have H:=arrowShiftAverage_tendstoZero ρ hρ hρ1 S j
  let K:=(arrowProductEmbedding ρ hρ hρ1 S).toContinuousLinearMap.adjoint
  have E:=K.continuous.continuousAt.tendsto.comp H
  change Tendsto (fun n=>K (arrowShiftAverage ρ hρ hρ1 S n (arrowProductEmbedding ρ hρ hρ1 S j))) atTop (𝓝 (K 0)) at E
  simp only [map_zero] at E
  have e:∀n,K (arrowShiftAverage ρ hρ hρ1 S n (arrowProductEmbedding ρ hρ hρ1 S j))=ambientArrowAverageOnLp ρ hρ hρ1 S n j:=by
    intro n
    rw [arrowShiftAverage_apply,map_smul,map_sum]
    unfold ambientArrowAverageOnLp ambientArrowShiftOnLp
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap,K]
  simpa only [e] using E
theorem ambientGraphGradient_shiftedClosed (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (k:ℤ) (F:ℕ→LineCylinderSpace) (u v:LineL2 ρ hρ hρ1) (j:LineJumpL2 ρ hρ hρ1 S)
    (hu:(u,v)∈(lineGeneratorGraph false S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure)
    (hF:Tendsto (fun n=>lineCylinderToLp ρ hρ hρ1 (F n)) atTop (𝓝 u))
    (hJ:Tendsto (fun n=>lineJumpVector false ρ hρ hρ1 S hS p L hZ (F n)) atTop (𝓝 j)):
    ∃G:ℕ→LineCylinderSpace,
      Tendsto (fun n=>(lineCylinderToLp ρ hρ hρ1 (G n),lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear false S hS p hp L hL hZ (G n)))) atTop
      (𝓝 (orderRerootHilbert ρ hρ hρ1 k u,orderRerootHilbert ρ hρ hρ1 k v))∧
      Tendsto (fun n=>lineJumpVector false ρ hρ hρ1 S hS p L hZ (G n)) atTop (𝓝 (ambientArrowShiftOnLp ρ hρ hρ1 S k j)):=by
  have hG:=orderGraph_closedShift ρ hρ hρ1 S hS p hp L hL hZ k (u,v) hu
  obtain ⟨j',G,hG',hj',_⟩:=lineJumpGraph_exists false ρ hρ hρ1 S hS p hp hpos L hL hZ _ hG
  have hG0:Tendsto (fun n=>lineCylinderToLp ρ hρ hρ1 (G n)) atTop (𝓝 (orderRerootHilbert ρ hρ hρ1 k u)):=continuous_fst.continuousAt.tendsto.comp hG'
  have E:=ambientGraphGradient_shiftOnLp ρ hρ hρ1 S hS p L hZ k F G u j j' hF hG0 hJ hj'
  exact ⟨G,hG',E ▸ hj'⟩
#print axioms ambientGraphGradient_shiftOnLp
#print axioms ambientArrowAverageOnLp_tendstoZero
#print axioms ambientGraphGradient_shiftedClosed
end
end ASEP1D
