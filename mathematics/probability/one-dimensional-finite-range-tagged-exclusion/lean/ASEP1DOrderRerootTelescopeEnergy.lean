import ASEP1DActualRankCrossedGeometry
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem orderReroot_comp (η:ℤ→Bool) (hη:labTwoSided η) (a b:ℤ):
    orderReroot (orderReroot η a) b=orderReroot η (a+b):=by
  ext x
  change palmOccupation (orderReroot η a) (orderPosition (orderReroot η a) b+unsqueeze x)=palmOccupation η (orderPosition η (a+b)+unsqueeze x)
  rw [orderReroot_palm η a hη.1 hη.2,orderPosition_reroot η a b hη.1 hη.2]
  congr 1
  ring
theorem orderReroot_rangeEnergy (η:ℤ→Bool) (hη:labTwoSided η) (F:(ℤ→Bool)→ℝ) (a:ℤ) (n:ℕ):
    (F (orderReroot η (a+(n:ℤ)))-F (orderReroot η a))^2≤
      (n:ℝ)*∑i∈Finset.range n,adjacentAnchorCost F (orderReroot η (a+(i:ℤ))):=by
  let f:=fun i:ℕ=>F (orderReroot η (a+(i:ℤ)))
  have H:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _=> (1:ℝ)) (fun i=>f (i+1)-f i)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at H
  rw [Finset.sum_range_sub] at H
  change (f n-f 0)^2≤_ at H
  simp only [f,Nat.cast_zero,add_zero] at H
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro i hi
  unfold adjacentAnchorCost
  rw [orderReroot_comp η hη]
  rw [show a+(i:ℤ)+1=a+((i+1:ℕ):ℤ) by push_cast;ring]
theorem orderReroot_signedEnergy (η:ℤ→Bool) (hη:labTwoSided η) (F:(ℤ→Bool)→ℝ) (r:ℤ):
    (F (orderReroot η r)-F η)^2≤
      (r.natAbs:ℝ)*∑i∈Finset.range r.natAbs,adjacentAnchorCost F (orderReroot η (min 0 r+(i:ℤ))):=by
  have H:=orderReroot_rangeEnergy η hη F (min 0 r) r.natAbs
  by_cases hr:0≤r
  · rw [min_eq_left hr] at H ⊢
    rw [zero_add,show (r.natAbs:ℤ)=r by omega,orderReroot_zero] at H
    exact H
  · rw [min_eq_right (by omega:r≤0)] at H ⊢
    rw [show r+(r.natAbs:ℤ)=0 by omega,orderReroot_zero] at H
    rw [←neg_sub,neg_sq] at H
    exact H
#print axioms orderReroot_comp
#print axioms orderReroot_rangeEnergy
#print axioms orderReroot_signedEnergy
end
end ASEP1D
