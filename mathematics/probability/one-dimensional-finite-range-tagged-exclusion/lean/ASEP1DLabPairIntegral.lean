import ASEP1DLabPastFutureSandwich
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000

theorem labPair_integral (μ ν:Measure LabTrajectory) (s t u v:NNReal)
    (h:Measure.map (fun a:LabTrajectory=>(a s,a t)) μ=Measure.map (fun a:LabTrajectory=>(a u,a v)) ν)
    (F G:(ℤ→Bool)→ℝ) (hF:Measurable F) (hG:Measurable G):
    (∫a,F (a s)*G (a t) ∂μ)=∫a,F (a u)*G (a v) ∂ν :=by
  have hf:Measurable (fun a:LabTrajectory=>(a s,a t)):=(measurable_pi_apply s).prodMk (measurable_pi_apply t)
  have hg:Measurable (fun a:LabTrajectory=>(a u,a v)):=(measurable_pi_apply u).prodMk (measurable_pi_apply v)
  have hFG:Measurable (fun x:(ℤ→Bool)×(ℤ→Bool)=>F x.1*G x.2):=(hF.comp measurable_fst).mul (hG.comp measurable_snd)
  exact (integral_map hf.aemeasurable hFG.aestronglyMeasurable).symm.trans (by rw [h,integral_map hg.aemeasurable hFG.aestronglyMeasurable])

theorem labPair_integral_diagonal (μ ν:Measure LabTrajectory) (s t u v:NNReal)
    (h:Measure.map (fun a:LabTrajectory=>(a s,a t)) μ=Measure.map (fun a:LabTrajectory=>(a u,a v)) ν)
    (F:(ℤ→Bool)→ℝ) (hF:Measurable F):
    (∫a,F (a s) ∂μ)=∫a,F (a u) ∂ν:=by
  simpa using labPair_integral μ ν s t u v h F (fun _=>1) hF measurable_const
#print axioms labPair_integral
#print axioms labPair_integral_diagonal
end
end ASEP1D
