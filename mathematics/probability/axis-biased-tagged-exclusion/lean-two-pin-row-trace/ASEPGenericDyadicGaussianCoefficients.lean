import ASEPGenericDyadicGaussianRecursion
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
def asepDyadicGaussianCoefficients:ℕ→(ℕ→ℝ)→ℕ→ℝ
  | 0,a,_=>a 0
  | n+1,a,j=>if j<2^n then asepDyadicGaussianCoefficients n (fun k=>(a (2*k)+a (2*k+1))/Real.sqrt 2) j
    else (a (2*(j-2^n))-a (2*(j-2^n)+1))/Real.sqrt 2
theorem asepDyadicGaussianCoefficientLinear (n:ℕ)(a z:ℕ→ℝ):
    (∑k∈Finset.range (2^n),a k*asepDyadicGaussianIncrement z n k)=
      ∑j∈Finset.range (2^n),asepDyadicGaussianCoefficients n a j*z j:=by
  induction n generalizing a with
  | zero=>simp [asepDyadicGaussianIncrement,asepDyadicGaussianCoefficients]
  | succ n ih=>
    rw [asepDyadicGaussianLinearSplit,ih]
    rw [pow_succ,mul_two,Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      simp [asepDyadicGaussianCoefficients,Finset.mem_range.mp hj]
    · apply Finset.sum_congr rfl
      intro j hj
      simp [asepDyadicGaussianCoefficients,show ¬2^n+j<2^n by omega]
theorem asepDyadicGaussianCoefficientOrthogonal (n:ℕ)(a:ℕ→ℝ):
    (∑j∈Finset.range (2^n),(asepDyadicGaussianCoefficients n a j)^2)=∑k∈Finset.range (2^n),(a k)^2:=by
  induction n generalizing a with
  | zero=>simp [asepDyadicGaussianCoefficients]
  | succ n ih=>
    have H:=asepDyadicGaussianOrthogonalSplit a (2^n)
    rw [pow_succ,mul_two,Finset.sum_range_add]
    have h1:(∑j∈Finset.range (2^n),(asepDyadicGaussianCoefficients (n+1) a j)^2)=
      ∑j∈Finset.range (2^n),((a (2*j)+a (2*j+1))/Real.sqrt 2)^2:=by
      calc
        _=(∑j∈Finset.range (2^n),(asepDyadicGaussianCoefficients n (fun k=>(a (2*k)+a (2*k+1))/Real.sqrt 2) j)^2):=by
          apply Finset.sum_congr rfl
          intro j hj
          simp [asepDyadicGaussianCoefficients,Finset.mem_range.mp hj]
        _=∑j∈Finset.range (2^n),((a (2*j)+a (2*j+1))/Real.sqrt 2)^2:=ih _
    have h2:(∑j∈Finset.range (2^n),(asepDyadicGaussianCoefficients (n+1) a (2^n+j))^2)=
      ∑j∈Finset.range (2^n),((a (2*j)-a (2*j+1))/Real.sqrt 2)^2:=by
      apply Finset.sum_congr rfl
      intro j hj
      simp [asepDyadicGaussianCoefficients,show ¬2^n+j<2^n by omega]
    rw [h1,h2]
    rw [←two_mul (2^n)]
    exact H
theorem asepDyadicGaussianIncrementJointCharacter (n:ℕ)(a:ℕ→ℝ):
    (∫z,asepCharacteristicPhase (∑k∈Finset.range (2^n),a k*asepDyadicGaussianIncrement z n k) ∂asepInfiniteGaussian ℕ)=
      (Real.exp (-(∑k∈Finset.range (2^n),(a k)^2)/2):ℂ):=by
  simp_rw [asepDyadicGaussianCoefficientLinear]
  rw [asepInfiniteGaussianFiniteCharacteristic,asepDyadicGaussianCoefficientOrthogonal]
#print axioms asepDyadicGaussianCoefficientLinear
#print axioms asepDyadicGaussianCoefficientOrthogonal
#print axioms asepDyadicGaussianIncrementJointCharacter
end
end ASEPTwoPin
