import ASEPGenericJ1InfiniteCadlag
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace ASEPBrownianVectorPath := borel _
local instance : BorelSpace ASEPBrownianVectorPath := ⟨rfl⟩
set_option maxHeartbeats 10000000
def asepBrownianInfiniteIncrement {I:Type*}(s t:I→NNReal)(x:ASEPBrownianVectorPath)(i:I×Fin 2):ℝ:=
  asepBrownianInfiniteEval x i.2 (t i.1)-asepBrownianInfiniteEval x i.2 (s i.1)
theorem asepBrownianInfiniteIncrementContinuous {I:Type*}(s t:I→NNReal):Continuous (asepBrownianInfiniteIncrement s t):=by
  apply continuous_pi;intro i
  exact (asepBrownianInfiniteEvalPathContinuous _ _).sub (asepBrownianInfiniteEvalPathContinuous _ _)
def asepBrownianInfiniteIntervalWidth {I:Type*}(s t:I→NNReal)(i:I):NNReal:=t i-s i
theorem asepBrownianDisjointMinDifference {I:Type*}(s t:I→NNReal)(hst:∀i,s i≤t i)
    (hdisj:∀i j,i≠j→t i≤s j∨t j≤s i)(i j:I):
    min (t i:ℝ) (t j:ℝ)-min (t i:ℝ) (s j:ℝ)-min (s i:ℝ) (t j:ℝ)+min (s i:ℝ) (s j:ℝ)=
      if i=j then (t i:ℝ)-(s i:ℝ) else 0:=by
  by_cases h:i=j
  · subst j
    have H:(s i:ℝ)≤(t i:ℝ):=by exact_mod_cast hst i
    rw [min_self,min_self,min_eq_right H,min_eq_left H,if_pos rfl]
    ring
  · rw [if_neg h]
    rcases hdisj i j h with hd|hd
    · have H:(t i:ℝ)≤(s j:ℝ):=by exact_mod_cast hd
      have hi:(s i:ℝ)≤(t i:ℝ):=by exact_mod_cast hst i
      have hj:(s j:ℝ)≤(t j:ℝ):=by exact_mod_cast hst j
      rw [min_eq_left (H.trans hj),min_eq_left H,min_eq_left (hi.trans (H.trans hj)),min_eq_left (hi.trans H)]
      ring
    · have H:(t j:ℝ)≤(s i:ℝ):=by exact_mod_cast hd
      have hi:(s i:ℝ)≤(t i:ℝ):=by exact_mod_cast hst i
      have hj:(s j:ℝ)≤(t j:ℝ):=by exact_mod_cast hst j
      rw [min_eq_right (H.trans hi),min_eq_right (hj.trans (H.trans hi)),min_eq_right H,min_eq_right (hj.trans H)]
      ring
theorem asepBrownianInfiniteDisjointCharacteristic {I:Type*}[Fintype I](A B C:ℝ)(s t:I→NNReal)
    (hst:∀i,s i≤t i)(hdisj:∀i j,i≠j→t i≤s j∨t j≤s i)(k:I×Fin 2→ℝ):
    (∫x,asepCharacteristicPhase (∑i:I×Fin 2,k i*asepBrownianInfiniteIncrement s t x i) ∂asepBrownianVectorBorelLaw A B C)=
    (Real.exp (-(∑i:I,((t i:ℝ)-(s i:ℝ))*((A*k (i,0)+B*k (i,1))^2+(C*k (i,1))^2))/2):ℂ):=by
  let u:=fun i:I×Bool=>if i.2 then t i.1 else s i.1
  let K:=fun i:(I×Bool)×Fin 2=>if i.1.2 then k (i.1.1,i.2) else -k (i.1.1,i.2)
  have H:=asepBrownianInfiniteValueCharacteristic A B C u K
  have hEq(x:ASEPBrownianVectorPath):
    (∑i:(I×Bool)×Fin 2,K i*asepBrownianInfiniteEval x i.2 (u i.1))=∑i:I×Fin 2,k i*asepBrownianInfiniteIncrement s t x i:=by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i hi
    unfold K u asepBrownianInfiniteIncrement
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true,if_true,if_false]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  simp_rw [hEq] at H
  rw [H]
  congr 4
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Fintype.sum_bool]
  simp_rw [Fintype.sum_prod_type,Fintype.sum_bool]
  unfold u K
  simp only [Bool.false_eq_true,if_true,if_false]
  rw [←Finset.sum_add_distrib]
  have hsum(j:I):
      min (t i:ℝ) (t j:ℝ)*asepBrownianCoeffDot A B C (fun a=>if a.1.2 then k (a.1.1,a.2) else -k (a.1.1,a.2)) (i,true) (j,true)+
      min (t i:ℝ) (s j:ℝ)*asepBrownianCoeffDot A B C (fun a=>if a.1.2 then k (a.1.1,a.2) else -k (a.1.1,a.2)) (i,true) (j,false)+
      (min (s i:ℝ) (t j:ℝ)*asepBrownianCoeffDot A B C (fun a=>if a.1.2 then k (a.1.1,a.2) else -k (a.1.1,a.2)) (i,false) (j,true)+
      min (s i:ℝ) (s j:ℝ)*asepBrownianCoeffDot A B C (fun a=>if a.1.2 then k (a.1.1,a.2) else -k (a.1.1,a.2)) (i,false) (j,false))=
      (if i=j then (t i:ℝ)-(s i:ℝ) else 0)*asepBrownianCoeffDot A B C k i j:=by
    rw [←asepBrownianDisjointMinDifference s t hst hdisj i j]
    unfold asepBrownianCoeffDot
    simp only [Bool.false_eq_true,if_true,if_false]
    ring
  simp_rw [hsum]
  rw [Finset.sum_eq_single i]
  · simp [asepBrownianCoeffDot,pow_two]
  · intro j hj hne;have H':i≠j:=Ne.symm hne;simp [H']
  · simp
theorem asepBrownianInfiniteDisjointGaussianLaw {I:Type*}[Fintype I](A B C:ℝ)(s t:I→NNReal)
    (hst:∀i,s i≤t i)(hdisj:∀i j,i≠j→t i≤s j∨t j≤s i):
    Measure.map (asepBrownianInfiniteIncrement s t) (asepBrownianVectorBorelLaw A B C)=
      asepFiniteLinearGaussian (asepTwoAxisGaussianBlockMatrix A B C (asepBrownianInfiniteIntervalWidth s t)):=by
  let μ:=Measure.map (asepBrownianInfiniteIncrement s t) (asepBrownianVectorBorelLaw A B C)
  haveI:IsProbabilityMeasure μ:=Measure.isProbabilityMeasure_map (asepBrownianInfiniteIncrementContinuous s t).measurable.aemeasurable
  let ν:=asepFiniteLinearGaussian (asepTwoAxisGaussianBlockMatrix A B C (asepBrownianInfiniteIntervalWidth s t))
  change μ=ν
  apply asepGenericFiniteCharacteristicMeasureEquality
  intro k
  let f:C(I×Fin 2→ℝ,ℂ):=⟨fun y=>asepCharacteristicPhase (∑i:I×Fin 2,k i*y i),by unfold asepCharacteristicPhase;fun_prop⟩
  change (∫x,f x ∂μ)=_
  rw [integral_map (asepBrownianInfiniteIncrementContinuous s t).measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  change (∫x,asepCharacteristicPhase (∑i:I×Fin 2,k i*asepBrownianInfiniteIncrement s t x i) ∂asepBrownianVectorBorelLaw A B C)=_
  rw [asepBrownianInfiniteDisjointCharacteristic A B C s t hst hdisj]
  unfold ν
  rw [asepFiniteLinearGaussianCharacteristic,asepTwoAxisGaussianBlockMatrixForm]
  simp [asepBrownianInfiniteIntervalWidth,NNReal.coe_sub (hst _)]
theorem asepBrownianInfiniteCadlagDisjointGaussianLaw {I:Type*}[Fintype I](A B C:ℝ)(s t:I→NNReal)
    (hst:∀i,s i≤t i)(hdisj:∀i j,i≠j→t i≤s j∨t j≤s i):
    Measure.map (fun x:ASEPJ1InfiniteCadlagPath=>fun i:I×Fin 2=>asepJ1InfiniteEval x i.2 (t i.1)-asepJ1InfiniteEval x i.2 (s i.1))
      (asepBrownianInfiniteCadlagLaw A B C:Measure ASEPJ1InfiniteCadlagPath)=
      asepFiniteLinearGaussian (asepTwoAxisGaussianBlockMatrix A B C (asepBrownianInfiniteIntervalWidth s t)):=by
  have hm:Measurable (fun x:ASEPJ1InfiniteCadlagPath=>fun i:I×Fin 2=>asepJ1InfiniteEval x i.2 (t i.1)-asepJ1InfiniteEval x i.2 (s i.1)):=
    measurable_pi_lambda _ fun i=>(asepJ1InfiniteEvalMeasurable _ _).sub (asepJ1InfiniteEvalMeasurable _ _)
  change Measure.map _ (Measure.map asepBrownianInfinitePath (asepBrownianVectorBorelLaw A B C))=_
  rw [Measure.map_map hm asepBrownianInfinitePathMeasurable]
  have h:(fun x:ASEPJ1InfiniteCadlagPath=>fun i:I×Fin 2=>asepJ1InfiniteEval x i.2 (t i.1)-asepJ1InfiniteEval x i.2 (s i.1))∘asepBrownianInfinitePath=asepBrownianInfiniteIncrement s t:=by
    funext x i
    simp [Function.comp_def,asepBrownianInfinitePathEval,asepBrownianInfiniteIncrement]
  rw [h]
  exact asepBrownianInfiniteDisjointGaussianLaw A B C s t hst hdisj
theorem asepBrownianInfiniteCadlagStartsZero (A B C:ℝ):∀ᵐx∂(asepBrownianInfiniteCadlagLaw A B C:Measure ASEPJ1InfiniteCadlagPath),∀k,asepJ1InfiniteEval x k 0=0:=by
  change ∀ᵐx∂Measure.map asepBrownianInfinitePath (asepBrownianVectorBorelLaw A B C),∀k,asepJ1InfiniteEval x k 0=0
  apply (ae_map_iff asepBrownianInfinitePathMeasurable.aemeasurable _).mpr
  · filter_upwards [asepBrownianVectorStartsZero A B C] with x hx
    intro k
    rw [asepBrownianInfinitePathEval]
    unfold asepBrownianInfiniteEval
    have h:asepBrownianTimeCompression 0=asepDyadicNode 0 0 (by decide):=by apply Subtype.ext;norm_num [asepBrownianTimeCompression,asepDyadicNode]
    rw [h,hx]
    simp
  · rw [show {x:ASEPJ1InfiniteCadlagPath|∀k,asepJ1InfiniteEval x k 0=0}=⋂k:Fin 2,{x|asepJ1InfiniteEval x k 0=0} by ext x;simp]
    exact MeasurableSet.iInter fun k=>measurableSet_eq_fun (asepJ1InfiniteEvalMeasurable _ _) measurable_const
#print axioms asepBrownianInfiniteCadlagDisjointGaussianLaw
#print axioms asepBrownianInfiniteCadlagStartsZero
#print axioms asepBrownianInfiniteIncrementContinuous
#print axioms asepBrownianDisjointMinDifference
#print axioms asepBrownianInfiniteDisjointCharacteristic
#print axioms asepBrownianInfiniteDisjointGaussianLaw
end
end ASEPTwoPin
