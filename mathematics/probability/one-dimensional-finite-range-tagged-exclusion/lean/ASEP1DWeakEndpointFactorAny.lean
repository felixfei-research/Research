import ASEP1DLineJumpRangeIsometry
import ASEP1DLineGraphEndpointWeak
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem lineWeakEndpoint_factorAny (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (T:NNReal)
    (F:ℕ→ℕ→LineCylinderSpace) (U V:ℕ→LineL2 ρ hρ hρ1) (J:ℕ→LineJumpL2 ρ hρ hρ1 S)
    (v:LineL2 ρ hρ hρ1) (j:LineJumpL2 ρ hρ hρ1 S) (χ:LinePathL2 S ρ hρ hρ1 p hp)
    (hF:∀n,Tendsto (fun k=>(lineCylinderToLp ρ hρ hρ1 (F n k),lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L hL hZ (F n k)))) atTop (𝓝 (U n,V n)))
    (hG:∀n,Tendsto (fun k=>lineJumpVector m ρ hρ hρ1 S hS p L hZ (F n k)) atTop (𝓝 (J n)))
    (hV:∀w,Tendsto (fun n=>inner ℝ w (V n)) atTop (𝓝 (inner ℝ w v)))
    (hJ:∀w,Tendsto (fun n=>inner ℝ w (J n)) atTop (𝓝 (inner ℝ w j)))
    (hχ:∀w,Tendsto (fun n=>inner ℝ w
      (lineObservedPullback m S hS ρ hρ hρ1 p hp hpos T (U n)-lineObservedPullback m S hS ρ hρ hρ1 p hp hpos 0 (U n))) atTop (𝓝 (inner ℝ w χ))):
    ∀K:LineJumpL2 ρ hρ hρ1 S→L[ℝ]LinePathL2 S ρ hρ hρ1 p hp,
    ∀I:LineL2 ρ hρ hρ1→L[ℝ]LinePathL2 S ρ hρ hρ1 p hp,
    (∀F:ℕ→LineCylinderSpace,∀u v:LineL2 ρ hρ hρ1,∀j:LineJumpL2 ρ hρ hρ1 S,
      Tendsto (fun n=>(lineCylinderToLp ρ hρ hρ1 (F n),lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L hL hZ (F n)))) atTop (𝓝 (u,v))→
      Tendsto (fun n=>lineJumpVector m ρ hρ hρ1 S hS p L hZ (F n)) atTop (𝓝 j)→
      lineObservedPullback m S hS ρ hρ hρ1 p hp hpos T u-lineObservedPullback m S hS ρ hρ hρ1 p hp hpos 0 u=K j+I v)→χ=K j+I v:=by
  intro K I h
  have E(w:LinePathL2 S ρ hρ hρ1 p hp):inner ℝ w χ=inner ℝ w (K j+I v):=by
    have E1:=hilbertFactor_weakTransfer K J j hJ w
    have E2:=hilbertFactor_weakTransfer I V v hV w
    have e(n:ℕ):lineObservedPullback m S hS ρ hρ hρ1 p hp hpos T (U n)-lineObservedPullback m S hS ρ hρ hρ1 p hp hpos 0 (U n)=K (J n)+I (V n):=h (F n) (U n) (V n) (J n) (hF n) (hG n)
    have H:=hχ w
    simp_rw [e,inner_add_right] at H
    rw [inner_add_right]
    exact tendsto_nhds_unique H (E1.add E2)
  have z:=E (χ-(K j+I v))
  have H:inner ℝ (χ-(K j+I v)) (χ-(K j+I v))=0:=by rw [inner_sub_right,z,sub_self]
  rw [real_inner_self_eq_norm_sq] at H
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith : ‖χ-(K j+I v)‖=0))
#print axioms lineWeakEndpoint_factorAny
end
end ASEP1D
