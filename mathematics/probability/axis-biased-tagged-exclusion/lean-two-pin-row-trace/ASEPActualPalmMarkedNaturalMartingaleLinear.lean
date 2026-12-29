import ASEPActualPalmMarkedRawBracketProductMartingale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def actualPalmMarkedNaturalMartingaleProperty (μ:Measure ActualPalmMarkedRealTimePath) (f:NNReal→ActualPalmMarkedRealTimePath→ℝ):Prop:=
    (∀t,@StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast t) (f t))∧
    (∀t,Integrable (f t) μ)∧
    ∀s t:NNReal,s≤t→∀B:Set ActualPalmMarkedRealTimePath,@MeasurableSet _ (actualPalmMarkedNaturalPast s) B→
      (∫a in B,f t a ∂μ)=∫a in B,f s a ∂μ

theorem actualPalmMarkedNaturalMartingaleZero (μ:Measure ActualPalmMarkedRealTimePath):
    actualPalmMarkedNaturalMartingaleProperty μ (fun _ _=>0):=by
  refine ⟨fun t=>stronglyMeasurable_const,fun _=>integrable_zero _ _ _,?_⟩
  simp

theorem actualPalmMarkedNaturalMartingaleAdd (μ:Measure ActualPalmMarkedRealTimePath) (f g:NNReal→ActualPalmMarkedRealTimePath→ℝ)
    (hf:actualPalmMarkedNaturalMartingaleProperty μ f) (hg:actualPalmMarkedNaturalMartingaleProperty μ g):
    actualPalmMarkedNaturalMartingaleProperty μ (fun t a=>f t a+g t a):=by
  refine ⟨fun t=>(hf.1 t).add (hg.1 t),fun t=>(hf.2.1 t).add (hg.2.1 t),?_⟩
  intro s t hst B hB
  rw [integral_add (hf.2.1 t).integrableOn (hg.2.1 t).integrableOn,integral_add (hf.2.1 s).integrableOn (hg.2.1 s).integrableOn,
    hf.2.2 s t hst B hB,hg.2.2 s t hst B hB]

theorem actualPalmMarkedNaturalMartingaleScale (μ:Measure ActualPalmMarkedRealTimePath) (f:NNReal→ActualPalmMarkedRealTimePath→ℝ)
    (hf:actualPalmMarkedNaturalMartingaleProperty μ f) (c:ℝ):
    actualPalmMarkedNaturalMartingaleProperty μ (fun t a=>c*f t a):=by
  refine ⟨fun t=>stronglyMeasurable_const.mul (hf.1 t),fun t=>(hf.2.1 t).const_mul c,?_⟩
  intro s t hst B hB
  rw [integral_const_mul,integral_const_mul,hf.2.2 s t hst B hB]

theorem actualPalmMarkedNaturalMartingaleFiniteSum {ι:Type*} (μ:Measure ActualPalmMarkedRealTimePath)
    (S:Finset ι) (f:ι→NNReal→ActualPalmMarkedRealTimePath→ℝ)
    (hf:∀i∈S,actualPalmMarkedNaturalMartingaleProperty μ (f i)):
    actualPalmMarkedNaturalMartingaleProperty μ (fun t a=>∑i∈S,f i t a):=by
  induction S using Finset.induction_on with
  | empty=>simpa using actualPalmMarkedNaturalMartingaleZero μ
  | insert i S hi ih=>
      simp_rw [Finset.sum_insert hi]
      exact actualPalmMarkedNaturalMartingaleAdd μ _ _ (hf i (Finset.mem_insert_self _ _)) (ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj)))

#print axioms actualPalmMarkedNaturalMartingaleZero
#print axioms actualPalmMarkedNaturalMartingaleAdd
#print axioms actualPalmMarkedNaturalMartingaleScale
#print axioms actualPalmMarkedNaturalMartingaleFiniteSum
end
end ASEPTwoPin
