import ASEPGenericBrownianInversionQuadratic
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace ASEPBrownianVectorPath := borel _
local instance : BorelSpace ASEPBrownianVectorPath := ⟨rfl⟩
set_option maxHeartbeats 10000000
theorem asepBrownianAugmentedScalarLinear {I:Type*}[Fintype I](t:I→NNReal)(u v:I→ℝ)(A B:ℝ)(i:Option I):
    A*asepBrownianAugmentedScalar t u i+B*asepBrownianAugmentedScalar t v i=
      asepBrownianAugmentedScalar t (fun j=>A*u j+B*v j) i:=by
  cases i with
  | none=>
    unfold asepBrownianAugmentedScalar
    rw [mul_neg,mul_neg,←neg_add,neg_inj,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro j hj;ring
  | some i=>unfold asepBrownianAugmentedScalar;ring
def asepBrownianAugmentedVector {I:Type*}[Fintype I](t:I→NNReal)(k:I×Fin 2→ℝ)(i:Option I×Fin 2):ℝ:=
  asepBrownianAugmentedScalar t (fun j=>k (j,i.2)) i.1
theorem asepBrownianAugmentedVectorQuadratic {I:Type*}[Fintype I](t:I→NNReal)(k:I×Fin 2→ℝ)(A B C:ℝ):
    (∑i:Option I,∑j:Option I,min (asepBrownianAugmentedTime t i:ℝ) (asepBrownianAugmentedTime t j:ℝ)*
      asepBrownianCoeffDot A B C (asepBrownianAugmentedVector t k) i j)=
    ∑i:I,∑j:I,min (t i:ℝ) (t j:ℝ)*asepBrownianCoeffDot A B C k i j:=by
  unfold asepBrownianCoeffDot asepBrownianAugmentedVector
  simp_rw [asepBrownianAugmentedScalarLinear t _ _ A B]
  have hC(i:Option I):C*asepBrownianAugmentedScalar t (fun j=>k (j,1)) i=
      asepBrownianAugmentedScalar t (fun j=>C*k (j,1)) i:=by
    simpa using asepBrownianAugmentedScalarLinear t (fun j=>k (j,1)) (fun j=>k (j,1)) C 0 i
  simp_rw [hC,mul_add,←mul_assoc,Finset.sum_add_distrib,asepBrownianAugmentedQuadratic]
  simp_rw [mul_add,←mul_assoc,Finset.sum_add_distrib]
theorem asepBrownianInfiniteValueCharacteristic {I:Type*}[Fintype I](A B C:ℝ)(t:I→NNReal)(k:I×Fin 2→ℝ):
    (∫x,asepCharacteristicPhase (∑i:I×Fin 2,k i*asepBrownianInfiniteEval x i.2 (t i.1)) ∂asepBrownianVectorBorelLaw A B C)=
      (Real.exp (-(∑i:I,∑j:I,min (t i:ℝ) (t j:ℝ)*asepBrownianCoeffDot A B C k i j)/2):ℂ):=by
  have H:=asepBrownianAllRealValueCharacteristic A B C (asepBrownianAugmentedTime t) (asepBrownianAugmentedVector t k)
  rw [asepBrownianAugmentedVectorQuadratic] at H
  rw [←H]
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_option]
  unfold asepBrownianInfiniteEval asepBrownianAugmentedVector asepBrownianAugmentedScalar asepBrownianAugmentedTime
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  have h1:(∑i:I,∑j:Fin 2,k (i,j)*((1+(t i:ℝ))*asepContinuousVectorEval x j (asepBrownianTimeCompression (t i))))=
      ∑i:I,∑j:Fin 2,((1+(t i:ℝ))*k (i,j))*asepContinuousVectorEval x j (asepBrownianTimeCompression (t i)):=by
    apply Finset.sum_congr rfl;intro i hi;apply Finset.sum_congr rfl;intro j hj;ring
  have h2:(∑i:I,∑j:Fin 2,k (i,j)*((t i:ℝ)*asepContinuousVectorEval x j ⊤))=
      ∑j:Fin 2,(∑i:I,(t i:ℝ)*k (i,j))*asepContinuousVectorEval x j ⊤:=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl;intro i hi;ring
  rw [h1,h2]
  simp_rw [neg_mul,Finset.sum_neg_distrib]
  ring
#print axioms asepBrownianAugmentedScalarLinear
#print axioms asepBrownianAugmentedVectorQuadratic
#print axioms asepBrownianInfiniteValueCharacteristic
end
end ASEPTwoPin
