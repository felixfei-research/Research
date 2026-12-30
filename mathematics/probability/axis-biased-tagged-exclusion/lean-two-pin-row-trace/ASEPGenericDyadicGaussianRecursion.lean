import ASEPGenericInfiniteGaussianProduct
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
def asepDyadicGaussianIncrement (z:ℕ→ℝ):ℕ→ℕ→ℝ
  | 0,_=>z 0
  | n+1,k=>(asepDyadicGaussianIncrement z n (k/2)+(if k%2=0 then 1 else -1)*z (2^n+k/2))/Real.sqrt 2
theorem asepDyadicGaussianIncrementEven (z:ℕ→ℝ) (n k:ℕ):
    asepDyadicGaussianIncrement z (n+1) (2*k)=(asepDyadicGaussianIncrement z n k+z (2^n+k))/Real.sqrt 2:=by
  simp [asepDyadicGaussianIncrement,Nat.mul_div_cancel_left k (by decide:0<2)]
theorem asepDyadicGaussianIncrementOdd (z:ℕ→ℝ) (n k:ℕ):
    asepDyadicGaussianIncrement z (n+1) (2*k+1)=(asepDyadicGaussianIncrement z n k-z (2^n+k))/Real.sqrt 2:=by
  simp [asepDyadicGaussianIncrement,Nat.mul_add_div (by decide:0<2),Nat.mul_add_mod,sub_eq_add_neg]
theorem asepSumRangeDouble {R:Type*} [AddCommMonoid R] (f:ℕ→R)(N:ℕ):
    (∑k∈Finset.range (2*N),f k)=∑k∈Finset.range N,(f (2*k)+f (2*k+1)):=by
  induction N with
  | zero=>simp
  | succ N ih=>
    rw [show 2*(N+1)=2*N+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ]
    ac_rfl
theorem asepDyadicGaussianLinearSplit (z:ℕ→ℝ)(n:ℕ)(a:ℕ→ℝ):
    (∑k∈Finset.range (2^(n+1)),a k*asepDyadicGaussianIncrement z (n+1) k)=
      (∑k∈Finset.range (2^n),((a (2*k)+a (2*k+1))/Real.sqrt 2)*asepDyadicGaussianIncrement z n k)+
      (∑k∈Finset.range (2^n),((a (2*k)-a (2*k+1))/Real.sqrt 2)*z (2^n+k)):=by
  rw [pow_succ,mul_comm (2^n),asepSumRangeDouble,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [asepDyadicGaussianIncrementEven,asepDyadicGaussianIncrementOdd]
  ring
theorem asepDyadicGaussianOrthogonalSplit (a:ℕ→ℝ)(N:ℕ):
    (∑k∈Finset.range N,((a (2*k)+a (2*k+1))/Real.sqrt 2)^2)+
      (∑k∈Finset.range N,((a (2*k)-a (2*k+1))/Real.sqrt 2)^2)=∑k∈Finset.range (2*N),(a k)^2:=by
  rw [←Finset.sum_add_distrib,asepSumRangeDouble]
  apply Finset.sum_congr rfl
  intro k hk
  rw [div_pow,div_pow,Real.sq_sqrt (by norm_num:0≤(2:ℝ))]
  ring
#print axioms asepDyadicGaussianIncrementEven
#print axioms asepDyadicGaussianIncrementOdd
#print axioms asepSumRangeDouble
#print axioms asepDyadicGaussianLinearSplit
#print axioms asepDyadicGaussianOrthogonalSplit
end
end ASEPTwoPin
