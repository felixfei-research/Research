import IwaniecActualLpFourierWitness
/-! A genuine dense-domain linear-map extension in normed spaces. No
bounded extension is assumed: the estimate on the dense submodule
constructs a continuous linear map with the same upper bound. -/
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 120000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

theorem actual_dense_linear_operator_bound
    (D : Submodule ℝ H) (A : D→ₗ[ℝ]H) (hDense : DenseRange (D.subtypeL : D→H))
    (M : ℝ) (hM : 0≤M) (hA : ∀ x : D,‖A x‖≤M*‖x‖) :
    ∃ T : H→L[ℝ]H, (∀ x : D,T x=A x) ∧ ‖T‖≤M := by
  let L := A.mkContinuous M hA
  have hi : Isometry (D.subtypeL : D→H) := fun x y=>rfl
  let T := L.extend D.subtypeL hDense hi.isUniformInducing
  have hEq (x : D) : T x=A x := L.extend_eq D.subtypeL hDense hi.isUniformInducing x
  refine ⟨T,hEq,ContinuousLinearMap.opNorm_le_bound T hM (fun x=>?_)⟩
  refine hDense.induction_on (p:=fun z=>‖T z‖≤M*‖z‖) x (isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)) ?_
  intro y
  change ‖T y‖≤M*‖(y:H)‖
  rw [hEq]
  exact hA y

theorem actual_dense_linear_operator_unique
    (D : Submodule ℝ H) (hDense : DenseRange (D.subtypeL : D→H))
    (T S : H→L[ℝ]H) (hEq : ∀ x : D,T x=S x) : T=S := by
  apply ContinuousLinearMap.ext
  intro x
  exact hDense.induction_on (p:=fun z=>T z=S z) x (isClosed_eq T.continuous S.continuous) hEq

theorem actual_operator_norm_from_upper_and_sharp_witnesses
    (T : H→L[ℝ]H) (M : ℝ) (hU : ‖T‖≤M)
    (hW : ∀ C<M,∃ x : H,0<‖x‖ ∧ C*‖x‖<‖T x‖) : ‖T‖=M := by
  apply le_antisymm hU
  by_contra h
  obtain ⟨x,hx,hC⟩ := hW ‖T‖ (lt_of_not_ge h)
  exact (not_lt_of_ge (T.le_opNorm x)) hC

#print axioms IwaniecMartin.actual_dense_linear_operator_bound
#print axioms IwaniecMartin.actual_dense_linear_operator_unique
#print axioms IwaniecMartin.actual_operator_norm_from_upper_and_sharp_witnesses
end IwaniecMartin
