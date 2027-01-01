import RobinCapsuleShiftedWeightedForm
import RobinUnitBallEigenExpansion
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2200000
theorem cap_radial_sq_closure (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) {z:Ambient d}
    (hz:z∈closure (actualCapsule d D ε)):capRadialSq (capTransverseIndices d) ε z∈Icc (0:ℝ) 1 := by
  have hC:Continuous (capRadialSq (capTransverseIndices d) ε):=by unfold capRadialSq;fun_prop
  exact closure_minimal (fun x hx=>cap_radial_sq_domain d hε hD hx) (isClosed_Icc.preimage hC) hz
theorem cap_weight_sq_bounds (d:ℕ) {D ε β:ℝ} (hε:0<ε) (hD:ε<D/2) (hη:ε*β∈Icc (0:ℝ) 1)
    {z:Ambient d} (hz:z∈closure (actualCapsule d D ε)):
    exp (-(ε*β))≤capWeight (capTransverseIndices d) ε (ε*β) z^2 ∧ capWeight (capTransverseIndices d) ε (ε*β) z^2≤1 := by
  have H:=cap_weight_bounds (capTransverseIndices d) ε hη z (cap_radial_sq_closure d hε hD hz)
  refine ⟨?_,?_⟩
  · rw [show -(ε*β)=(- (ε*β)/2)+(- (ε*β)/2) by ring,exp_add,←sq]
    exact (sq_le_sq₀ (exp_pos _).le (cap_weight_pos _ _ _ _).le).2 H.1
  · have HH:capWeight (capTransverseIndices d) ε (ε*β) z^2≤(1:ℝ)^2:=(sq_le_sq₀ (cap_weight_pos _ _ _ _).le zero_le_one).2 H.2
    simpa using HH
theorem cap_shifted_residual_abs_bound (d:ℕ) {D ε β:ℝ} (hε:0<ε) (hD:ε<D/2) (hη:ε*β∈Icc (0:ℝ) 1)
    {z:Ambient d} (hz:z∈closure (actualCapsule d D ε)):
    |capResidual (capTransverseIndices d) ε (ε*β) z-robinEigenvalue (capUnitBall d) (ε*β) 0/ε^2|≤2*ε*β^3 := by
  have H:=cap_residual_bounds (capTransverseIndices d) hε hη z (cap_radial_sq_closure d hε hD hz)
  rw [cap_transverse_card] at H
  have L:=cap_unit_ball_expansion d hη
  have hε2:0<ε^2:=sq_pos_of_pos hε
  apply abs_le.2
  constructor
  · apply (le_of_mul_le_mul_right _ hε2)
    rw [sub_mul,div_mul_cancel₀ _ hε2.ne']
    have E:-(2*ε*β^3)*ε^2= -(2*(ε*β)^3):=by ring
    rw [E,mul_comm (capResidual _ _ _ _)]
    linarith [H.1,L.2]
  · apply (le_of_mul_le_mul_right _ hε2)
    rw [sub_mul,div_mul_cancel₀ _ hε2.ne']
    have E:2*ε*β^3*ε^2=2*(ε*β)^3:=by ring
    rw [E,mul_comm (capResidual _ _ _ _)]
    linarith [H.2,L.1]
#print axioms cap_radial_sq_closure
#print axioms cap_weight_sq_bounds
#print axioms cap_shifted_residual_abs_bound
end RobinFull
