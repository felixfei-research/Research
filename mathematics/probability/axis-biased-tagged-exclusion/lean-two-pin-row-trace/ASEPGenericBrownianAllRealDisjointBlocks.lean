import ASEPGenericBrownianDisjointDyadicBlocks
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace ASEPBrownianVectorPath := borel _
local instance : BorelSpace ASEPBrownianVectorPath := ⟨rfl⟩
set_option maxHeartbeats 10000000
theorem asepContinuousVectorEvalTimeContinuous (x:ASEPBrownianVectorPath)(l:Fin 2):Continuous (asepContinuousVectorEval x l):=by
  fin_cases l <;> simp [asepContinuousVectorEval] <;> exact ContinuousMap.continuous _
theorem asepContinuousVectorEvalPathContinuous (t:ASEPBrownianInterval)(l:Fin 2):Continuous (fun x:ASEPBrownianVectorPath=>asepContinuousVectorEval x l t):=by
  fin_cases l
  · exact (continuous_eval_const t).comp continuous_fst
  · exact (continuous_eval_const t).comp continuous_snd
theorem asepBrownianAllRealDisjointBlockCharacteristic {I:Type*}[Fintype I](A B C:ℝ)(s t:I→ASEPBrownianInterval)
    (hst:∀i,s i≤t i)(hdisj:∀i j,i≠j→t i≤s j∨t j≤s i)(k:I×Fin 2→ℝ):
    (∫x,asepCharacteristicPhase (∑i:I×Fin 2,k i*(asepContinuousVectorEval x i.2 (t i.1)-
      asepContinuousVectorEval x i.2 (s i.1))) ∂asepBrownianVectorBorelLaw A B C)=
      (Real.exp (-(∑i:I,((t i:ℝ)-(s i:ℝ))*((A*k (i,0)+B*k (i,1))^2+(C*k (i,1))^2))/2):ℂ):=by
  let f:=fun (s' t':I→ASEPBrownianInterval) (x:ASEPBrownianVectorPath)=>asepCharacteristicPhase
    (∑i:I×Fin 2,k i*(asepContinuousVectorEval x i.2 (t' i.1)-asepContinuousVectorEval x i.2 (s' i.1)))
  let s':=fun n i=>asepDyadicFloorNode n (s i)
  let t':=fun n i=>asepDyadicFloorNode n (t i)
  have hf(s' t':I→ASEPBrownianInterval):Continuous (f s' t'):=by
    unfold f asepCharacteristicPhase
    have H(i:I×Fin 2):Continuous (fun x:ASEPBrownianVectorPath=>asepContinuousVectorEval x i.2 (t' i.1)-asepContinuousVectorEval x i.2 (s' i.1)):=
      (asepContinuousVectorEvalPathContinuous _ _).sub (asepContinuousVectorEvalPathContinuous _ _)
    fun_prop
  have hNorm(s' t':I→ASEPBrownianInterval)(x:ASEPBrownianVectorPath):‖f s' t' x‖≤1:=by
    unfold f asepCharacteristicPhase
    rw [Complex.norm_exp];simp
  have hPhase:Continuous asepCharacteristicPhase:=by unfold asepCharacteristicPhase;fun_prop
  have hlim(x:ASEPBrownianVectorPath):Tendsto (fun n=>f (s' n) (t' n) x) atTop (𝓝 (f s t x)):=by
    apply hPhase.continuousAt.tendsto.comp
    apply tendsto_finset_sum
    intro i hi
    exact (((asepContinuousVectorEvalTimeContinuous x i.2).continuousAt.tendsto.comp (asepDyadicFloorNodeLimit (t i.1))).sub
      ((asepContinuousVectorEvalTimeContinuous x i.2).continuousAt.tendsto.comp (asepDyadicFloorNodeLimit (s i.1)))).const_mul _
  have H:Tendsto (fun n:ℕ=>∫x,f (s' n) (t' n) x ∂asepBrownianVectorBorelLaw A B C) atTop
      (𝓝 (∫x,f s t x ∂asepBrownianVectorBorelLaw A B C)):=
    tendsto_integral_of_dominated_convergence (fun _=>1) (fun n=>(hf _ _).measurable.aestronglyMeasurable) (integrable_const _) (fun n=>Eventually.of_forall (hNorm _ _)) (Eventually.of_forall hlim)
  let v:=fun (s' t':I→ASEPBrownianInterval)=> (Real.exp (-(∑i:I,((t' i:ℝ)-(s' i:ℝ))*((A*k (i,0)+B*k (i,1))^2+(C*k (i,1))^2))/2):ℂ)
  have hEq(n:ℕ):(∫x,f (s' n) (t' n) x ∂asepBrownianVectorBorelLaw A B C)=v (s' n) (t' n):=by
    let a:=fun i=>asepDyadicFloorIndex n (s i)
    let b:=fun i=>asepDyadicFloorIndex n (t i)
    have hab(i:I):a i≤b i:=asepDyadicFloorIndexMono n (hst i)
    have hb(i:I):b i≤2^n:=asepDyadicFloorIndexLE n _
    have hd(i j:I)(q:ℕ)(h1:a i≤q)(h2:q<b i)(h3:a j≤q)(h4:q<b j):i=j:=by
      by_contra hn
      rcases hdisj i j hn with h|h
      · have H:b i≤a j:=asepDyadicFloorIndexMono n h
        omega
      · have H:b j≤a i:=asepDyadicFloorIndexMono n h
        omega
    have H:=asepBrownianDisjointDyadicBlockCharacteristic A B C n a b hab hb hd k
    change (∫x,f (s' n) (t' n) x ∂asepBrownianVectorBorelLaw A B C)=_
    rw [show (∫x,f (s' n) (t' n) x ∂asepBrownianVectorBorelLaw A B C)=
      ∫x,asepCharacteristicPhase (∑i:I×Fin 2,k i*(asepContinuousVectorEval x i.2 (asepDyadicNode n (b i.1) (hb i.1))-
      asepContinuousVectorEval x i.2 (asepDyadicNode n (a i.1) ((hab i.1).trans (hb i.1))))) ∂asepBrownianVectorBorelLaw A B C from rfl,H]
    unfold v s' t' a b asepDyadicFloorNode asepDyadicNode
    congr 2
    congr 2
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hv:Tendsto (fun n=>v (s' n) (t' n)) atTop (𝓝 (v s t)):=by
    unfold v
    apply Complex.continuous_ofReal.continuousAt.tendsto.comp
    apply Real.continuous_exp.continuousAt.tendsto.comp
    apply Filter.Tendsto.div_const
    apply Tendsto.neg
    apply tendsto_finset_sum
    intro i hi
    exact (((continuous_subtype_val.continuousAt.tendsto.comp (asepDyadicFloorNodeLimit (t i))).sub
      (continuous_subtype_val.continuousAt.tendsto.comp (asepDyadicFloorNodeLimit (s i)))).mul_const _)
  simp_rw [hEq] at H
  exact tendsto_nhds_unique H hv
#print axioms asepContinuousVectorEvalTimeContinuous
#print axioms asepContinuousVectorEvalPathContinuous
#print axioms asepBrownianAllRealDisjointBlockCharacteristic
end
end ASEPTwoPin
