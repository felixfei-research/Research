import ASEP1DGenericHilbertTransfer
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem hilbertRangeFactorization_bound {V H G:Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (A:V→ₗ[ℝ] H) (B:V→ₗ[ℝ] G) (C:ℝ) (hC:0≤C)
    (h:∀v,‖B v‖≤C*‖A v‖):
    ∃K:H→L[ℝ] G,(∀v,K (A v)=B v)∧∀x,‖K x‖≤C*‖x‖:=by
  obtain ⟨K,hK⟩:=hilbertRangeFactorization A B C hC h
  let Q:=(LinearMap.range A).topologicalClosure
  letI:CompleteSpace Q:=by haveI:IsClosed (Q:Set H):=(LinearMap.range A).isClosed_topologicalClosure;infer_instance
  let P: H→L[ℝ] H:=Q.subtypeL.comp Q.orthogonalProjection
  have hP:∀x,‖P x‖≤‖x‖:=by
    intro x
    change ‖Q.orthogonalProjection x‖≤_
    exact (Q.orthogonalProjection.le_opNorm x).trans (by linarith only [mul_le_mul_of_nonneg_right Q.orthogonalProjection_norm_le (norm_nonneg x)])
  have hQ:∀x∈Q,‖K x‖≤C*‖x‖:=by
    apply closure_minimal
    · intro x hx
      obtain ⟨v,rfl⟩:=LinearMap.mem_range.mp hx
      change ‖K (A v)‖≤C*‖A v‖
      rw [show K (A v)=B v from hK v]
      exact h v
    · exact isClosed_le K.continuous.norm (continuous_const.mul continuous_norm)
  refine ⟨K.comp P,?_,?_⟩
  · intro v
    let a:Q:=⟨A v,(LinearMap.range A).le_topologicalClosure (LinearMap.mem_range.mpr ⟨v,rfl⟩)⟩
    change K ((Q.orthogonalProjection (a:H)):H)=B v
    rw [Submodule.orthogonalProjection_mem_subspace_eq_self]
    exact hK v
  · intro x
    change ‖K (P x)‖≤_
    exact (hQ (P x) (Q.orthogonalProjection x).property).trans (mul_le_mul_of_nonneg_left (hP x) hC)
theorem linearIsometry_adjoint_leftInverse {H G:Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (A:H→ₗᵢ[ℝ]G) (x:H):A.toContinuousLinearMap.adjoint (A x)=x:=by
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,LinearIsometry.coe_toContinuousLinearMap,A.inner_map_map]
theorem linearIsometry_adjoint_contract {H G:Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (A:H→ₗᵢ[ℝ]G) (x:G):‖A.toContinuousLinearMap.adjoint x‖≤‖x‖:=by
  let y:=A.toContinuousLinearMap.adjoint x
  have E:‖y‖^2=inner ℝ x (A y):=by rw [←real_inner_self_eq_norm_sq];exact ContinuousLinearMap.adjoint_inner_left _ _ _
  have H:=abs_real_inner_le_norm x (A y)
  rw [LinearIsometry.norm_map,←E,abs_of_nonneg (sq_nonneg _)] at H
  change ‖y‖≤_
  nlinarith [norm_nonneg y,norm_nonneg x]
#print axioms hilbertRangeFactorization_bound
#print axioms linearIsometry_adjoint_leftInverse
#print axioms linearIsometry_adjoint_contract
end
end ASEP1D
