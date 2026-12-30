import ASEP1DPhysicalInfiniteFCLT
import ASEPGenericBrownianInfiniteDisjointLaw
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
local instance : MeasurableSpace ASEPBrownianPath := borel _
local instance : BorelSpace ASEPBrownianPath := ⟨rfl⟩
local instance : MeasurableSpace ASEPBrownianVectorPath := borel _
local instance : BorelSpace ASEPBrownianVectorPath := ⟨rfl⟩
set_option maxHeartbeats 5000000
theorem horizontalBrownianVector_zero (A:ℝ):∀ᵐx∂asepBrownianVectorBorelLaw A 0 0,x.2=0:=by
  unfold asepBrownianVectorBorelLaw
  apply (ae_map_iff (asepBrownianVectorFromNoiseBorel A 0 0).aemeasurable _).mpr
  · exact Eventually.of_forall fun z=>by unfold asepBrownianVectorFromNoise;split<;>simp
  · exact (isClosed_eq continuous_snd continuous_const).measurableSet
theorem horizontalBrownianInfiniteNoise (A:ℝ) (z:ℕ×Fin 2→ℝ) (t:NNReal):
    asepJ1InfiniteEval (asepBrownianInfinitePath (asepBrownianVectorFromNoise A 0 0 z)) 1 t=0:=by
  rw [asepBrownianInfinitePathEval]
  have H:(asepBrownianVectorFromNoise A 0 0 z).2=0:=by unfold asepBrownianVectorFromNoise;split<;>simp
  simp [asepBrownianInfiniteEval,asepContinuousVectorEval,H]
theorem horizontalBrownianInfinite_axisOneZero (A:ℝ) (t:NNReal):
    ∀ᵐx∂(asepBrownianInfiniteCadlagLaw A 0 0:Measure ASEPJ1InfiniteCadlagPath),asepJ1InfiniteEval x 1 t=0:=by
  change ∀ᵐx∂Measure.map asepBrownianInfinitePath (asepBrownianVectorBorelLaw A 0 0),asepJ1InfiniteEval x 1 t=0
  apply (ae_map_iff asepBrownianInfinitePathMeasurable.aemeasurable (measurableSet_eq_fun (asepJ1InfiniteEvalMeasurable _ _) measurable_const)).mpr
  filter_upwards [horizontalBrownianVector_zero A] with x hx
  rw [asepBrownianInfinitePathEval]
  simp [asepBrownianInfiniteEval,asepContinuousVectorEval,hx]
theorem horizontalBrownianInfinite_disjointCharacteristic {I:Type*}[Fintype I](c:ℝ)(hc:0≤c)(s t:I→NNReal)
    (hst:∀i,s i≤t i)(hdisj:∀i j,i≠j→t i≤s j∨t j≤s i)(k:I→ℝ):
    (∫x,asepCharacteristicPhase (∑i:I,k i*(asepJ1InfiniteEval x 0 (t i)-asepJ1InfiniteEval x 0 (s i)))∂(asepBrownianInfiniteCadlagLaw (Real.sqrt c) 0 0:Measure ASEPJ1InfiniteCadlagPath))=
    (Real.exp (-(∑i:I,((t i:ℝ)-(s i:ℝ))*c*(k i)^2)/2):ℂ):=by
  let f:=fun x:I×Fin 2→ℝ=>asepCharacteristicPhase (∑i:I,k i*x (i,0))
  have hf:Measurable f:=by unfold f asepCharacteristicPhase;fun_prop
  have hm:Measurable (fun x:ASEPJ1InfiniteCadlagPath=>fun i:I×Fin 2=>asepJ1InfiniteEval x i.2 (t i.1)-asepJ1InfiniteEval x i.2 (s i.1)):=measurable_pi_lambda _ fun i=>(asepJ1InfiniteEvalMeasurable _ _).sub (asepJ1InfiniteEvalMeasurable _ _)
  have H:=asepBrownianInfiniteCadlagDisjointGaussianLaw (Real.sqrt c) 0 0 s t hst hdisj
  change (∫x,f ((fun x:ASEPJ1InfiniteCadlagPath=>fun i:I×Fin 2=>asepJ1InfiniteEval x i.2 (t i.1)-asepJ1InfiniteEval x i.2 (s i.1)) x)∂(asepBrownianInfiniteCadlagLaw (Real.sqrt c) 0 0:Measure ASEPJ1InfiniteCadlagPath))=_
  rw [←integral_map hm.aemeasurable hf.aestronglyMeasurable,H]
  let k2:=fun i:I×Fin 2=>if i.2=0 then k i.1 else 0
  have he(x:I×Fin 2→ℝ):f x=asepCharacteristicPhase (∑i:I×Fin 2,k2 i*x i):=by
    unfold f k2
    rw [Fintype.sum_prod_type]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Fin.sum_univ_two]
    simp
  simp_rw [he]
  rw [asepFiniteLinearGaussianCharacteristic,asepTwoAxisGaussianBlockMatrixForm]
  congr 2
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp [asepBrownianInfiniteIntervalWidth,NNReal.coe_sub (hst i),k2,mul_pow,Real.sq_sqrt hc]
  ring
#print axioms horizontalBrownianVector_zero
#print axioms horizontalBrownianInfiniteNoise
#print axioms horizontalBrownianInfinite_axisOneZero
#print axioms horizontalBrownianInfinite_disjointCharacteristic
end
end ASEP1D
