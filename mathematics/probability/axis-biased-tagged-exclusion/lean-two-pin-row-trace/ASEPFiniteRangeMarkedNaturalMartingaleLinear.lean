import ASEPFiniteRangeMarkedMixedBracketMartingaleScaling
import ASEPActualPalmMarkedNaturalMartingaleLinear
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def asepFiniteRangeMarkedNaturalMartingaleProperty (D:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedRealTimePath D)) (f:NNReal→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ):Prop:=
    (∀t,@StronglyMeasurable _ _ _ ((asepFiniteRangeMarkedNaturalPast D) t) (f t))∧
    (∀t,Integrable (f t) μ)∧
    ∀s t:NNReal,s≤t→∀B:Set (ASEPFiniteRangeMarkedRealTimePath D),@MeasurableSet _ ((asepFiniteRangeMarkedNaturalPast D) s) B→
      (∫a in B,f t a ∂μ)=∫a in B,f s a ∂μ

theorem asepFiniteRangeMarkedNaturalMartingaleZero (D:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedRealTimePath D)):
    asepFiniteRangeMarkedNaturalMartingaleProperty D μ (fun _ _=>0):=by
  refine ⟨fun t=>stronglyMeasurable_const,fun _=>integrable_zero _ _ _,?_⟩
  simp

theorem asepFiniteRangeMarkedNaturalMartingaleAdd (D:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedRealTimePath D)) (f g:NNReal→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ)
    (hf:asepFiniteRangeMarkedNaturalMartingaleProperty D μ f) (hg:asepFiniteRangeMarkedNaturalMartingaleProperty D μ g):
    asepFiniteRangeMarkedNaturalMartingaleProperty D μ (fun t a=>f t a+g t a):=by
  refine ⟨fun t=>(hf.1 t).add (hg.1 t),fun t=>(hf.2.1 t).add (hg.2.1 t),?_⟩
  intro s t hst B hB
  rw [integral_add (hf.2.1 t).integrableOn (hg.2.1 t).integrableOn,integral_add (hf.2.1 s).integrableOn (hg.2.1 s).integrableOn,
    hf.2.2 s t hst B hB,hg.2.2 s t hst B hB]

theorem asepFiniteRangeMarkedNaturalMartingaleScale (D:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedRealTimePath D)) (f:NNReal→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ)
    (hf:asepFiniteRangeMarkedNaturalMartingaleProperty D μ f) (c:ℝ):
    asepFiniteRangeMarkedNaturalMartingaleProperty D μ (fun t a=>c*f t a):=by
  refine ⟨fun t=>stronglyMeasurable_const.mul (hf.1 t),fun t=>(hf.2.1 t).const_mul c,?_⟩
  intro s t hst B hB
  rw [integral_const_mul,integral_const_mul,hf.2.2 s t hst B hB]

theorem asepFiniteRangeMarkedNaturalMartingaleFiniteSum (D:Finset Site) {ι:Type*} (μ:Measure (ASEPFiniteRangeMarkedRealTimePath D))
    (S:Finset ι) (f:ι→NNReal→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ)
    (hf:∀i∈S,asepFiniteRangeMarkedNaturalMartingaleProperty D μ (f i)):
    asepFiniteRangeMarkedNaturalMartingaleProperty D μ (fun t a=>∑i∈S,f i t a):=by
  induction S using Finset.induction_on with
  | empty=>simpa using asepFiniteRangeMarkedNaturalMartingaleZero D μ
  | insert i S hi ih=>
      simp_rw [Finset.sum_insert hi]
      exact asepFiniteRangeMarkedNaturalMartingaleAdd D μ _ _ (hf i (Finset.mem_insert_self _ _)) (ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj)))

#print axioms asepFiniteRangeMarkedNaturalMartingaleZero
#print axioms asepFiniteRangeMarkedNaturalMartingaleAdd
#print axioms asepFiniteRangeMarkedNaturalMartingaleScale
#print axioms asepFiniteRangeMarkedNaturalMartingaleFiniteSum
end
end ASEPTwoPin
