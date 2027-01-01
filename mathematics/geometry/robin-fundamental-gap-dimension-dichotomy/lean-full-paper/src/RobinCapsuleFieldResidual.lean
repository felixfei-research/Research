import RobinCapsuleFieldDerivative
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal ContDiff BigOperators
namespace RobinFull
set_option maxHeartbeats 1600000
def capResidual {n:ℕ} (S:Finset (Fin n)) (ε η:ℝ) (x:Point n):ℝ:=
  -(∑ i:Fin n,bulkPartial i (capDrift S ε η i) x)-(∑ i:Fin n,(capDrift S ε η i x)^2)
theorem cap_residual_scaled {n:ℕ} (S:Finset (Fin n)) {ε:ℝ} (hε:0<ε) (η:ℝ) (x:Point n):
    ε^2*capResidual S ε η x=-(S.card*capsuleLogCoeff S.card η (capRadialSq S ε x)-2*η^2*capRadialSq S ε x/(S.card+2))-(capsuleLogCoeff S.card η (capRadialSq S ε x))^2*capRadialSq S ε x := by
  classical
  let c:=capsuleLogCoeff S.card η (capRadialSq S ε x)
  have h1:(∑ i:Fin n,bulkPartial i (capDrift S ε η i) x)=(S.card:ℝ)*c/ε^2-2*η^2*capRadialSq S ε x/((S.card+2)*ε^2):=by
    simp_rw [cap_drift_partial S hε.ne' η x]
    rw [Finset.sum_ite_mem,Finset.univ_inter]
    change (∑ i∈S,(c/ε^2-2*η^2*(x i)^2/((S.card+2)*ε^4)))=_
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    unfold capRadialSq
    rw [Finset.mul_sum,Finset.sum_div]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i hi
      have hm:(S.card:ℝ)+2≠0:=by positivity
      field_simp <;> ring
  have h2:(∑ i:Fin n,capDrift S ε η i x^2)=c^2*capRadialSq S ε x/ε^2:=by
    unfold capDrift
    simp_rw [ite_pow,zero_pow (by norm_num:2≠0)]
    rw [Finset.sum_ite_mem,Finset.univ_inter]
    change (∑ i∈S,(c*x i/ε^2)^2)=_
    unfold capRadialSq
    rw [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    field_simp <;> ring
  unfold capResidual
  rw [h1,h2]
  change ε^2*(-((S.card:ℝ)*c/ε^2-2*η^2*capRadialSq S ε x/((S.card+2)*ε^2))-c^2*capRadialSq S ε x/ε^2)=_
  have hm:(S.card:ℝ)+2≠0:=by positivity
  field_simp
  unfold c;ring
theorem cap_residual_bounds {n:ℕ} (S:Finset (Fin n)) {ε η:ℝ} (hε:0<ε) (hη:η∈Icc (0:ℝ) 1) (x:Point n) (hx:capRadialSq S ε x∈Icc (0:ℝ) 1):
    capsuleTransverseBase S.card η≤ε^2*capResidual S ε η x ∧ ε^2*capResidual S ε η x≤capsuleTransverseBase S.card η+2*η^3:=by
  rw [cap_residual_scaled S hε η x]
  exact capsule_transverse_residual S.card hη hx
#print axioms cap_residual_scaled
#print axioms cap_residual_bounds
end RobinFull
