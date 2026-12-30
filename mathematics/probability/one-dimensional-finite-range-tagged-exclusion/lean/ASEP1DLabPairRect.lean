import ASEP1DLabConditionalWeight
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000

theorem labPair_rect_real (μ:Measure LabTrajectory) [IsFiniteMeasure μ] (s t:NNReal)
    (A B:Set (ℤ→Bool)) (hA:MeasurableSet A) (hB:MeasurableSet B):
    (Measure.map (fun a:LabTrajectory=>(a s,a t)) μ (A×ˢ B)).toReal=
      ∫a,A.indicator (fun _=>(1:ℝ)) (a s)*B.indicator (fun _=>(1:ℝ)) (a t) ∂μ:=by
  let f:=fun a:LabTrajectory=>(a s,a t)
  have hf:Measurable f:=(measurable_pi_apply s).prodMk (measurable_pi_apply t)
  have h:(fun a=>A.indicator (fun _=>(1:ℝ)) (a s)*B.indicator (fun _=>(1:ℝ)) (a t))=(f ⁻¹' (A×ˢ B)).indicator (fun _=>(1:ℝ)):=by
    ext a;unfold f;by_cases h:a s∈A<;>by_cases H:a t∈B<;>simp [h,H]
  change (Measure.map f μ (A×ˢ B)).toReal=_
  rw [Measure.map_apply hf (hA.prod hB),h,integral_indicator (hf (hA.prod hB)),integral_const]
  simp [Measure.real]

theorem labPair_rect_law (μ ν:Measure LabTrajectory) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s t u v:NNReal)
    (h:∀A B:Set (ℤ→Bool),MeasurableSet A→MeasurableSet B→
      (∫a,A.indicator (fun _=>(1:ℝ)) (a s)*B.indicator (fun _=>(1:ℝ)) (a t) ∂μ)=
        ∫a,A.indicator (fun _=>(1:ℝ)) (a u)*B.indicator (fun _=>(1:ℝ)) (a v) ∂ν):
    Measure.map (fun a:LabTrajectory=>(a s,a t)) μ=Measure.map (fun a:LabTrajectory=>(a u,a v)) ν:=by
  haveI:IsFiniteMeasure (Measure.map (fun a:LabTrajectory=>(a s,a t)) μ):=Measure.isFiniteMeasure_map _ _
  haveI:IsFiniteMeasure (Measure.map (fun a:LabTrajectory=>(a u,a v)) ν):=Measure.isFiniteMeasure_map _ _
  apply Measure.ext_prod
  intro A B hA hB
  have H:=h A B hA hB
  rw [←labPair_rect_real μ s t A B hA hB,←labPair_rect_real ν u v A B hA hB] at H
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp H

#print axioms labPair_rect_real
#print axioms labPair_rect_law
end
end ASEP1D
