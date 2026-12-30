import ASEP1DAmbientGraphAverageWeak
import ASEP1DLineGraphEndpointBounded
import ASEP1DLineGraphEndpointWeak
import ASEP1DOrderRerootHilbertGroup
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2800000
theorem ambientShiftedEndpointAverage (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (T:NNReal)
    (U M J:ℕ→LineL2 ρ hρ hρ1) (J₀:LineL2 ρ hρ hρ1)
    (W:ℕ→LineJumpL2 ρ hρ hρ1 S) (w:LineJumpL2 ρ hρ hρ1 S)
    (F:ℕ→ℕ→LineCylinderSpace)
    (hM:Tendsto M atTop (𝓝 0))
    (hJ:∀v,Tendsto (fun n=>inner ℝ v (J n)) atTop (𝓝 (inner ℝ v J₀)))
    (hW:∀v,Tendsto (fun n=>inner ℝ v (W n)) atTop (𝓝 (inner ℝ v w)))
    (hG:∀n,(U n,M n-(J n-orderRerootHilbert ρ hρ hρ1 (-1) (J n)))∈
      (lineGeneratorGraph false S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure)
    (hF:∀n,Tendsto (fun k=>lineCylinderToLp ρ hρ hρ1 (F n k)) atTop (𝓝 (U n)))
    (hF':∀n,Tendsto (fun k=>lineJumpVector false ρ hρ hρ1 S hS p L hZ (F n k)) atTop (𝓝 (W n))):
    ∃χ:ℤ→LinePathL2 S ρ hρ hρ1 p hp,
      (∀k a,Tendsto (fun n=>inner ℝ a
        (lineObservedPullback false S hS ρ hρ hρ1 p hp hpos T (orderRerootHilbert ρ hρ hρ1 k (U n))-
          lineObservedPullback false S hS ρ hρ hρ1 p hp hpos 0 (orderRerootHilbert ρ hρ hρ1 k (U n)))) atTop (𝓝 (inner ℝ a (χ k))))∧
      ∀n:ℕ,‖((n:ℝ)+1)⁻¹•∑k∈Finset.range (n+1),χ (k:ℤ)‖≤
        Real.sqrt (T:ℝ)*‖ambientArrowAverageOnLp ρ hρ hρ1 S n w‖+(T:ℝ)*(2*‖J₀‖/((n:ℝ)+1)):=by
  let V:=fun n=>M n-(J n-orderRerootHilbert ρ hρ hρ1 (-1) (J n))
  let v:= -(J₀-orderRerootHilbert ρ hρ hρ1 (-1) J₀)
  have hV:=actualRankAmbientDrift_weakLimit ρ hρ hρ1 M J J₀ hM hJ
  obtain ⟨K,I,hK,hI,hE⟩:=lineGraphEndpoint_boundedFactorization false S hS ρ hρ hρ1 p hp hpos L hL hZ T
  let A:=ambientArrowShiftOnLp ρ hρ hρ1 S
  let P:=orderRerootHilbert ρ hρ hρ1
  let χ:=fun k=>K (A k w)+I (P k v)
  refine ⟨χ,?_,?_⟩
  · intro k a
    have H(n:ℕ):lineObservedPullback false S hS ρ hρ hρ1 p hp hpos T (P k (U n))-
          lineObservedPullback false S hS ρ hρ hρ1 p hp hpos 0 (P k (U n))=K (A k (W n))+I (P k (V n)):=by
      obtain ⟨G,hG',hG''⟩:=ambientGraphGradient_shiftedClosed ρ hρ hρ1 S hS p hp hpos L hL hZ k (F n) (U n) (V n) (W n) (hG n) (hF n) (hF' n)
      exact hE G _ _ _ hG' hG''
    change Tendsto (fun n=>inner ℝ a (lineObservedPullback false S hS ρ hρ hρ1 p hp hpos T (P k (U n))-lineObservedPullback false S hS ρ hρ hρ1 p hp hpos 0 (P k (U n)))) atTop (𝓝 (inner ℝ a (K (A k w)+I (P k v))))
    simp_rw [H,inner_add_right]
    have E1:=hilbertFactor_weakTransfer K (fun n=>A k (W n)) (A k w) (hilbertFactor_weakTransfer (A k) W w hW) a
    have E2:=hilbertFactor_weakTransfer I (fun n=>P k (V n)) (P k v) (hilbertFactor_weakTransfer (P k).toContinuousLinearMap V v hV) a
    exact E1.add E2
  · intro n
    let c:ℝ:=((n:ℝ)+1)⁻¹
    let b:=ambientArrowAverageOnLp ρ hρ hρ1 S n w
    let d:=c•(P (-1) J₀-P (n:ℤ) J₀)
    have hAvg:(c•∑k∈Finset.range (n+1),χ (k:ℤ))=K b+I d:=by
      unfold χ
      rw [Finset.sum_add_distrib,smul_add,←map_sum,←map_sum,←map_smul,←map_smul]
      have e1:c•∑k∈Finset.range (n+1),A (k:ℤ) w=b:=by unfold b ambientArrowAverageOnLp; simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,c,A]
      have e2:c•∑k∈Finset.range (n+1),P (k:ℤ) v=d:=ambientFlux_shiftedAverage ρ hρ hρ1 J₀ n
      rw [e1,e2]
    have hD:‖d‖≤2*‖J₀‖/((n:ℝ)+1):=by
      unfold d c
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans
      rw [LinearIsometry.norm_map,LinearIsometry.norm_map]
      ring_nf
      exact le_rfl
    change ‖c•∑k∈Finset.range (n+1),χ (k:ℤ)‖≤Real.sqrt (T:ℝ)*‖b‖+_
    rw [hAvg]
    exact (norm_add_le _ _).trans (add_le_add (hK b) ((hI d).trans (mul_le_mul_of_nonneg_left hD (NNReal.coe_nonneg T))))
#print axioms ambientShiftedEndpointAverage
end
end ASEP1D
