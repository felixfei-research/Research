import ASEPGenericBrownianPrefixQuadratic
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace ASEPBrownianVectorPath := borel _
local instance : BorelSpace ASEPBrownianVectorPath := ⟨rfl⟩
set_option maxHeartbeats 10000000
theorem asepBrownianAllRealPrefixDifferenceCharacteristic {I:Type*}[Fintype I](A B C:ℝ)(t:I→ASEPBrownianInterval)(k:I×Fin 2→ℝ):
    (∫x,asepCharacteristicPhase (∑i:I×Fin 2,k i*(asepContinuousVectorEval x i.2 (t i.1)-
      asepContinuousVectorEval x i.2 (⊥:ASEPBrownianInterval))) ∂asepBrownianVectorBorelLaw A B C)=
      (Real.exp (-(∑i:I,∑j:I,min (t i:ℝ) (t j:ℝ)*asepBrownianCoeffDot A B C k i j)/2):ℂ):=by
  let f:=fun (t':I→ASEPBrownianInterval) (x:ASEPBrownianVectorPath)=>asepCharacteristicPhase
    (∑i:I×Fin 2,k i*(asepContinuousVectorEval x i.2 (t' i.1)-asepContinuousVectorEval x i.2 ⊥))
  let t':=fun n i=>asepDyadicFloorNode n (t i)
  have hf(t':I→ASEPBrownianInterval):Continuous (f t'):=by
    unfold f asepCharacteristicPhase
    have H(i:I×Fin 2):Continuous (fun x:ASEPBrownianVectorPath=>asepContinuousVectorEval x i.2 (t' i.1)-asepContinuousVectorEval x i.2 ⊥):=
      (asepContinuousVectorEvalPathContinuous _ _).sub (asepContinuousVectorEvalPathContinuous _ _)
    fun_prop
  have hNorm(t':I→ASEPBrownianInterval)(x:ASEPBrownianVectorPath):‖f t' x‖≤1:=by
    unfold f asepCharacteristicPhase
    rw [Complex.norm_exp];simp
  have hPhase:Continuous asepCharacteristicPhase:=by unfold asepCharacteristicPhase;fun_prop
  have hlim(x:ASEPBrownianVectorPath):Tendsto (fun n=>f (t' n) x) atTop (𝓝 (f t x)):=by
    apply hPhase.continuousAt.tendsto.comp
    apply tendsto_finset_sum
    intro i hi
    exact (((asepContinuousVectorEvalTimeContinuous x i.2).continuousAt.tendsto.comp (asepDyadicFloorNodeLimit (t i.1))).sub_const _).const_mul _
  have H:Tendsto (fun n:ℕ=>∫x,f (t' n) x ∂asepBrownianVectorBorelLaw A B C) atTop
      (𝓝 (∫x,f t x ∂asepBrownianVectorBorelLaw A B C)):=
    tendsto_integral_of_dominated_convergence (fun _=>1) (fun n=>(hf _).measurable.aestronglyMeasurable) (integrable_const _) (fun n=>Eventually.of_forall (hNorm _)) (Eventually.of_forall hlim)
  let v:=fun (t':I→ASEPBrownianInterval)=> (Real.exp (-(∑i:I,∑j:I,min (t' i:ℝ) (t' j:ℝ)*asepBrownianCoeffDot A B C k i j)/2):ℂ)
  have hEq(n:ℕ):(∫x,f (t' n) x ∂asepBrownianVectorBorelLaw A B C)=v (t' n):=by
    let b:=fun i=>asepDyadicFloorIndex n (t i)
    have hb(i:I):b i≤2^n:=asepDyadicFloorIndexLE n _
    have HH:=asepBrownianPrefixDyadicCharacteristic A B C n b hb k
    have h0:asepDyadicNode n 0 (Nat.zero_le _)=(⊥:ASEPBrownianInterval):=by apply Subtype.ext;norm_num [asepDyadicNode]
    rw [h0] at HH
    change (∫x,f (t' n) x ∂asepBrownianVectorBorelLaw A B C)=_
    rw [show (∫x,f (t' n) x ∂asepBrownianVectorBorelLaw A B C)=
      ∫x,asepCharacteristicPhase (∑i:I×Fin 2,k i*(asepContinuousVectorEval x i.2 (asepDyadicNode n (b i.1) (hb i.1))-
      asepContinuousVectorEval x i.2 ⊥)) ∂asepBrownianVectorBorelLaw A B C from rfl,HH]
    unfold v t' b asepDyadicFloorNode asepDyadicNode
    congr 4
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    change min (asepDyadicFloorIndex n (t i):ℝ) (asepDyadicFloorIndex n (t j):ℝ)/(2:ℝ)^n*_=min ((asepDyadicFloorIndex n (t i):ℝ)/(2:ℝ)^n) ((asepDyadicFloorIndex n (t j):ℝ)/(2:ℝ)^n)*_
    by_cases hij:(asepDyadicFloorIndex n (t i):ℝ)≤(asepDyadicFloorIndex n (t j):ℝ)
    · rw [min_eq_left hij,min_eq_left (div_le_div_of_nonneg_right hij (by positivity))]
    · have hh:=le_of_not_ge hij
      rw [min_eq_right hh,min_eq_right (div_le_div_of_nonneg_right hh (by positivity))]
  have hv:Tendsto (fun n=>v (t' n)) atTop (𝓝 (v t)):=by
    unfold v
    apply Complex.continuous_ofReal.continuousAt.tendsto.comp
    apply Real.continuous_exp.continuousAt.tendsto.comp
    apply Filter.Tendsto.div_const
    apply Tendsto.neg
    apply tendsto_finset_sum
    intro i hi
    apply tendsto_finset_sum
    intro j hj
    exact ((continuous_subtype_val.continuousAt.tendsto.comp (asepDyadicFloorNodeLimit (t i))).min
      (continuous_subtype_val.continuousAt.tendsto.comp (asepDyadicFloorNodeLimit (t j)))).mul_const _
  simp_rw [hEq] at H
  exact tendsto_nhds_unique H hv
theorem asepBrownianAllRealValueCharacteristic {I:Type*}[Fintype I](A B C:ℝ)(t:I→ASEPBrownianInterval)(k:I×Fin 2→ℝ):
    (∫x,asepCharacteristicPhase (∑i:I×Fin 2,k i*asepContinuousVectorEval x i.2 (t i.1)) ∂asepBrownianVectorBorelLaw A B C)=
      (Real.exp (-(∑i:I,∑j:I,min (t i:ℝ) (t j:ℝ)*asepBrownianCoeffDot A B C k i j)/2):ℂ):=by
  rw [←asepBrownianAllRealPrefixDifferenceCharacteristic A B C t k]
  apply integral_congr_ae
  filter_upwards [asepBrownianVectorStartsZero A B C] with x hx
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [show (⊥:ASEPBrownianInterval)=asepDyadicNode 0 0 (by decide) by apply Subtype.ext;norm_num [asepDyadicNode],hx,sub_zero]
#print axioms asepBrownianAllRealPrefixDifferenceCharacteristic
#print axioms asepBrownianAllRealValueCharacteristic
end
end ASEPTwoPin
