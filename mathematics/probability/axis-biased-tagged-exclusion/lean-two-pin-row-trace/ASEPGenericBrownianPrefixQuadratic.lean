import ASEPGenericWeakAEContinuousMapping
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
theorem asepPrefixBlockQuadratic {I:Type*}[Fintype I](N:ℕ)(b:I→ℕ)(hb:∀i,b i≤N)(c:I→ℝ):
    (∑q:Fin N,(∑i:I,if q.val<b i then c i else 0)^2)=∑i:I,∑j:I,(min (b i) (b j):ℝ)*c i*c j:=by
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have h(q:Fin N):(if q.val<b i then c i else 0)*(if q.val<b j then c j else 0)=
      if 0≤q.val∧q.val<min (b i) (b j) then c i*c j else 0:=by
    by_cases h1:q.val<b i <;> by_cases h2:q.val<b j <;> simp [h1,h2,lt_min_iff]
  simp_rw [h]
  rw [asepFinIntervalConstantSum N 0 (min (b i) (b j)) (Nat.zero_le _) ((min_le_left _ _).trans (hb i))]
  push_cast
  ring
def asepBrownianCoeffDot {I:Type*}(A B C:ℝ)(k:I×Fin 2→ℝ)(i j:I):ℝ:=
  (A*k (i,0)+B*k (i,1))*(A*k (j,0)+B*k (j,1))+(C*k (i,1))*(C*k (j,1))
local instance : MeasurableSpace ASEPBrownianVectorPath := borel _
local instance : BorelSpace ASEPBrownianVectorPath := ⟨rfl⟩
theorem asepBrownianPrefixDyadicCharacteristic {I:Type*}[Fintype I](A B C:ℝ)(n:ℕ)(b:I→ℕ)
    (hb:∀i,b i≤2^n)(k:I×Fin 2→ℝ):
    (∫x,asepCharacteristicPhase (∑i:I×Fin 2,k i*
      (asepContinuousVectorEval x i.2 (asepDyadicNode n (b i.1) (hb i.1))-
       asepContinuousVectorEval x i.2 (asepDyadicNode n 0 (Nat.zero_le _)))) ∂asepBrownianVectorBorelLaw A B C)=
      (Real.exp (-(∑i:I,∑j:I,((min (b i) (b j):ℝ)/(2:ℝ)^n)*asepBrownianCoeffDot A B C k i j)/2):ℂ):=by
  let H:=fun (q:Fin (2^n)×Fin 2)=>∑i:I,if q.1.val < b i then k (i,q.2) else 0
  have he(x:ASEPBrownianVectorPath):
      (∑i:I×Fin 2,k i*(asepContinuousVectorEval x i.2 (asepDyadicNode n (b i.1) (hb i.1))-
       asepContinuousVectorEval x i.2 (asepDyadicNode n 0 (Nat.zero_le _))))=
      ∑q:Fin (2^n)×Fin 2,H q*asepBrownianVectorDyadicIncrement n x q:=by
    simp_rw [←asepBrownianDyadicInterval n 0 _ (Nat.zero_le _) (hb _) x _,Nat.zero_le,true_and]
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    unfold H
    simp_rw [Finset.sum_mul]
    calc
      _=(∑i:I,∑q:Fin (2^n),∑l:Fin 2,k (i,l)*(if q.val < b i then asepBrownianVectorDyadicIncrement n x (q,l) else 0)):=by
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_comm
      _=∑q:Fin (2^n),∑i:I,∑l:Fin 2,k (i,l)*(if q.val < b i then asepBrownianVectorDyadicIncrement n x (q,l) else 0):=Finset.sum_comm
      _=_:=by
        apply Finset.sum_congr rfl
        intro q hq
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l hl
        apply Finset.sum_congr rfl
        intro i hi
        by_cases h:q.val < b i <;> simp [h,mul_comm]
  simp_rw [he]
  rw [asepBrownianVectorBorelDyadicCharacteristic]
  congr 2
  have h1(q:Fin (2^n)):A*H (q,0)+B*H (q,1)=∑i:I,if q.val < b i then A*k (i,0)+B*k (i,1) else 0:=by
    unfold H
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h:q.val < b i <;> simp [h]
  have h2(q:Fin (2^n)):C*H (q,1)=∑i:I,if q.val < b i then C*k (i,1) else 0:=by
    unfold H
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h:q.val < b i <;> simp [h]
  simp_rw [h1,h2,mul_add,Finset.sum_add_distrib]
  rw [←Finset.mul_sum,←Finset.mul_sum,asepPrefixBlockQuadratic _ b hb,asepPrefixBlockQuadratic _ b hb]
  simp_rw [Finset.mul_sum]
  rw [←Finset.sum_add_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  unfold asepBrownianCoeffDot
  ring
#print axioms asepPrefixBlockQuadratic
#print axioms asepBrownianPrefixDyadicCharacteristic
end
end ASEPTwoPin
