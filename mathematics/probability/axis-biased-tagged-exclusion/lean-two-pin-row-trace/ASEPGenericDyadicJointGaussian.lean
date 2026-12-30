import ASEPGenericDyadicPolygonNodes
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem asepDyadicJointGaussian (n:ℕ)(a:ℕ→Fin 2→ℝ):
    (∫z,asepCharacteristicPhase (∑l:Fin 2,∑k∈Finset.range (2^n),a k l*asepDyadicGaussianIncrement (fun j=>z (j,l)) n k) ∂asepInfiniteGaussian (ℕ×Fin 2))=
    (Real.exp (-(∑l:Fin 2,∑k∈Finset.range (2^n),(a k l)^2)/2):ℂ):=by
  simp_rw [asepDyadicGaussianCoefficientLinear]
  let s:Finset (ℕ×Fin 2):=(Finset.range (2^n)).product Finset.univ
  let c:ℕ×Fin 2→ℝ:=fun i=>asepDyadicGaussianCoefficients n (fun k=>a k i.2) i.1
  have h(z:ℕ×Fin 2→ℝ):(∑l:Fin 2,∑j∈Finset.range (2^n),asepDyadicGaussianCoefficients n (fun k=>a k l) j*z (j,l))=∑i∈s,c i*z i:=by
    rw [Finset.sum_comm]
    unfold s c
    exact (Finset.sum_product (Finset.range (2^n)) Finset.univ (fun i:ℕ×Fin 2=>asepDyadicGaussianCoefficients n (fun k=>a k i.2) i.1*z i)).symm
  simp_rw [h]
  rw [asepInfiniteGaussianFiniteCharacteristic]
  congr 2
  have he:(∑i∈s,(c i)^2)=(∑l:Fin 2,∑k∈Finset.range (2^n),(a k l)^2):=by
    unfold s c
    calc
      _=(∑j∈Finset.range (2^n),∑l:Fin 2,(asepDyadicGaussianCoefficients n (fun k=>a k l) j)^2):=
        Finset.sum_product (Finset.range (2^n)) Finset.univ (fun i:ℕ×Fin 2=>(asepDyadicGaussianCoefficients n (fun k=>a k i.2) i.1)^2)
      _=∑l:Fin 2,∑j∈Finset.range (2^n),(asepDyadicGaussianCoefficients n (fun k=>a k l) j)^2:=Finset.sum_comm
      _=_:=by
        apply Finset.sum_congr rfl
        intro l hl
        exact asepDyadicGaussianCoefficientOrthogonal n (fun k=>a k l)
  rw [he]
theorem asepBrownianBothGoodNoiseAE:
    ∀ᵐz∂asepInfiniteGaussian (ℕ×Fin 2),∀l:Fin 2,(fun j=>z (j,l))∈asepBrownianGoodNoise:=by
  rw [ae_all_iff]
  intro l
  exact asepDyadicGaussianEventuallyNoiseBound (ℕ×Fin 2) (fun j=>(j,l))
theorem asepDyadicScaleSquared (n:ℕ):(asepDyadicScale n)^2=((2:ℝ)^n)⁻¹:=by
  unfold asepDyadicScale
  rw [←pow_mul, Nat.mul_comm n 2,pow_mul,inv_pow,Real.sq_sqrt (by norm_num:0≤(2:ℝ)),inv_pow]
#print axioms asepDyadicJointGaussian
#print axioms asepBrownianBothGoodNoiseAE
#print axioms asepDyadicScaleSquared
end
end ASEPTwoPin
