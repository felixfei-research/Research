import ASEP1DLineGraphEndpointTransfer
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem lineGraphEndpoint_weakLimit (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (T:NNReal)
    (F:ℕ→ℕ→LineCylinderSpace) (U V:ℕ→LineL2 ρ hρ hρ1) (J:ℕ→LineJumpL2 ρ hρ hρ1 S)
    (v:LineL2 ρ hρ hρ1) (j:LineJumpL2 ρ hρ hρ1 S)
    (hF:∀n,Tendsto (fun k=>(lineCylinderToLp ρ hρ hρ1 (F n k),lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L hL hZ (F n k)))) atTop (𝓝 (U n,V n)))
    (hG:∀n,Tendsto (fun k=>lineJumpVector m ρ hρ hρ1 S hS p L hZ (F n k)) atTop (𝓝 (J n)))
    (hV:∀w,Tendsto (fun n=>inner ℝ w (V n)) atTop (𝓝 (inner ℝ w v)))
    (hJ:∀w,Tendsto (fun n=>inner ℝ w (J n)) atTop (𝓝 (inner ℝ w j))):
    ∃χ:LinePathL2 S ρ hρ hρ1 p hp,∀w,Tendsto (fun n=>inner ℝ w
      (lineObservedPullback m S hS ρ hρ hρ1 p hp hpos T (U n)-lineObservedPullback m S hS ρ hρ hρ1 p hp hpos 0 (U n))) atTop (𝓝 (inner ℝ w χ)):=by
  obtain ⟨K,I,h⟩:=lineGraphEndpoint_factorization m S hS ρ hρ hρ1 p hp hpos L hL hZ T
  refine ⟨K j+I v,?_⟩
  intro w
  have E1:=hilbertFactor_weakTransfer K J j hJ w
  have E2:=hilbertFactor_weakTransfer I V v hV w
  have e(n:ℕ):lineObservedPullback m S hS ρ hρ hρ1 p hp hpos T (U n)-lineObservedPullback m S hS ρ hρ hρ1 p hp hpos 0 (U n)=K (J n)+I (V n):=h (F n) (U n) (V n) (J n) (hF n) (hG n)
  simp_rw [e,inner_add_right]
  exact E1.add E2
theorem actualRankAmbientDrift_weakLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (M J:ℕ→LineL2 ρ hρ hρ1) (J₀:LineL2 ρ hρ hρ1)
    (hM:Tendsto M atTop (𝓝 0))
    (hJ:∀w,Tendsto (fun n=>inner ℝ w (J n)) atTop (𝓝 (inner ℝ w J₀))):
    ∀w,Tendsto (fun n=>inner ℝ w (M n-(J n-orderRerootHilbert ρ hρ hρ1 (-1) (J n)))) atTop
      (𝓝 (inner ℝ w (-(J₀-orderRerootHilbert ρ hρ hρ1 (-1) J₀)))):=by
  intro w
  have H:=hilbertFactor_weakTransfer (orderRerootHilbert ρ hρ hρ1 (-1)).toContinuousLinearMap J J₀ hJ w
  have E:Tendsto (fun n=>inner ℝ w (M n)) atTop (𝓝 (inner ℝ w (0:LineL2 ρ hρ hρ1))):=((tendsto_const_nhds (x:=w)).inner hM)
  simp only [inner_zero_right] at E
  simp_rw [inner_sub_right,inner_neg_right]
  simpa only [zero_sub,inner_sub_right,LinearIsometry.coe_toContinuousLinearMap] using E.sub ((hJ w).sub H)
#print axioms lineGraphEndpoint_weakLimit
#print axioms actualRankAmbientDrift_weakLimit
end
end ASEP1D
