import ASEPGenericDisjointBlockQuadratic
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace ASEPBrownianVectorPath := borel _
local instance : BorelSpace ASEPBrownianVectorPath := ⟨rfl⟩
set_option maxHeartbeats 10000000
theorem asepBrownianVectorBorelDyadicCharacteristic (A B C:ℝ)(n:ℕ)(k:Fin (2^n)×Fin 2→ℝ):
    (∫x,asepCharacteristicPhase (∑i:Fin (2^n)×Fin 2,k i*asepBrownianVectorDyadicIncrement n x i) ∂asepBrownianVectorBorelLaw A B C)=
      (Real.exp (-(∑i:Fin (2^n),((2:ℝ)^n)⁻¹*((A*k (i,0)+B*k (i,1))^2+(C*k (i,1))^2))/2):ℂ):=by
  let f:C(Fin (2^n)×Fin 2→ℝ,ℂ):=⟨fun x=>asepCharacteristicPhase (∑i:Fin (2^n)×Fin 2,k i*x i),by unfold asepCharacteristicPhase;fun_prop⟩
  have hf(x:Fin (2^n)×Fin 2→ℝ):‖f x‖≤1:=by
    change ‖asepCharacteristicPhase _‖≤1
    unfold asepCharacteristicPhase
    rw [Complex.norm_exp]
    simp
  have H:=asepBrownianVectorBorelDyadicWeak A B C n f 1 zero_le_one hf
  change (∫x,asepCharacteristicPhase (∑i:Fin (2^n)×Fin 2,k i*asepBrownianVectorDyadicIncrement n x i) ∂asepBrownianVectorBorelLaw A B C)=_
  rw [show (∫x,asepCharacteristicPhase (∑i:Fin (2^n)×Fin 2,k i*asepBrownianVectorDyadicIncrement n x i) ∂asepBrownianVectorBorelLaw A B C)=∫x,f (asepBrownianVectorDyadicIncrement n x) ∂asepBrownianVectorBorelLaw A B C from rfl,H]
  change (∫x,asepCharacteristicPhase (∑i:Fin (2^n)×Fin 2,k i*x i) ∂asepFiniteLinearGaussian (asepTwoAxisGaussianBlockMatrix A B C (fun _:Fin (2^n)=>asepDyadicWidth n)))=_
  rw [asepFiniteLinearGaussianCharacteristic,asepTwoAxisGaussianBlockMatrixForm]
  simp [asepDyadicWidth]
theorem asepBrownianDisjointDyadicBlockCharacteristic {I:Type*}[Fintype I](A B C:ℝ)(n:ℕ)(a b:I→ℕ)
    (ha:∀i,a i≤b i)(hb:∀i,b i≤2^n)(hdisj:∀i j q,a i≤q→q<b i→a j≤q→q<b j→i=j)(k:I×Fin 2→ℝ):
    (∫x,asepCharacteristicPhase (∑i:I×Fin 2,k i*
      (asepContinuousVectorEval x i.2 (asepDyadicNode n (b i.1) (hb i.1))-
       asepContinuousVectorEval x i.2 (asepDyadicNode n (a i.1) ((ha i.1).trans (hb i.1))))) ∂asepBrownianVectorBorelLaw A B C)=
      (Real.exp (-(∑i:I,(((b i:ℝ)-a i)/(2:ℝ)^n)*((A*k (i,0)+B*k (i,1))^2+(C*k (i,1))^2))/2):ℂ):=by
  let H:=fun (q:Fin (2^n)×Fin 2)=>∑i:I,if a i ≤ q.1.val ∧ q.1.val < b i then k (i,q.2) else 0
  have he(x:ASEPBrownianVectorPath):
      (∑i:I×Fin 2,k i*(asepContinuousVectorEval x i.2 (asepDyadicNode n (b i.1) (hb i.1))-
       asepContinuousVectorEval x i.2 (asepDyadicNode n (a i.1) ((ha i.1).trans (hb i.1)))))=
      ∑q:Fin (2^n)×Fin 2,H q*asepBrownianVectorDyadicIncrement n x q:=by
    simp_rw [←asepBrownianDyadicInterval n _ _ (ha _) (hb _) x _]
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    unfold H
    simp_rw [Finset.sum_mul]
    calc
      _=(∑i:I,∑q:Fin (2^n),∑l:Fin 2,k (i,l)*(if a i ≤ q.val ∧ q.val < b i then asepBrownianVectorDyadicIncrement n x (q,l) else 0)):=by
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_comm
      _=∑q:Fin (2^n),∑i:I,∑l:Fin 2,k (i,l)*(if a i ≤ q.val ∧ q.val < b i then asepBrownianVectorDyadicIncrement n x (q,l) else 0):=Finset.sum_comm
      _=_:=by
        apply Finset.sum_congr rfl
        intro q hq
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l hl
        apply Finset.sum_congr rfl
        intro i hi
        by_cases h:a i ≤ q.val ∧ q.val < b i <;> simp [h,mul_comm]
  simp_rw [he]
  rw [asepBrownianVectorBorelDyadicCharacteristic]
  congr 2
  have h1(q:Fin (2^n)):A*H (q,0)+B*H (q,1)=∑i:I,if a i ≤ q.val ∧ q.val < b i then A*k (i,0)+B*k (i,1) else 0:=by
    unfold H
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h:a i ≤ q.val ∧ q.val < b i <;> simp [h]
  have h2(q:Fin (2^n)):C*H (q,1)=∑i:I,if a i ≤ q.val ∧ q.val < b i then C*k (i,1) else 0:=by
    unfold H
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h:a i ≤ q.val ∧ q.val < b i <;> simp [h]
  simp_rw [h1,h2,mul_add,Finset.sum_add_distrib]
  rw [←Finset.mul_sum,←Finset.mul_sum,asepDisjointBlockQuadratic _ a b ha hb hdisj,asepDisjointBlockQuadratic _ a b ha hb hdisj]
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  congr 2
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring
#print axioms asepBrownianVectorBorelDyadicCharacteristic
#print axioms asepBrownianDisjointDyadicBlockCharacteristic
end
end ASEPTwoPin
