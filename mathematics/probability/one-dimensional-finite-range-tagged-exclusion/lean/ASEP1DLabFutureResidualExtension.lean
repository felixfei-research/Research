import ASEP1DLabMixtureBackwardResidual
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000

theorem labFutureResidual_extend {Ω:Type*} [MeasurableSpace Ω] (μ ν:Measure Ω)
    (f g:Ω→LabTrajectory) (hf:Measurable f) (hg:Measurable g)
    (R T:Ω→ℝ) (hR:Integrable R μ) (hT:Integrable T ν) (a b:ℝ) (t:NNReal)
    (h0:∀A∈labFutureEvents t,a*(∫x in f ⁻¹' A,R x ∂μ)+b*(∫x in g ⁻¹' A,T x ∂ν)=0)
    (B:Set LabTrajectory) (hB:@MeasurableSet _ (labFuture t) B):
    a*(∫x in f ⁻¹' B,R x ∂μ)+b*(∫x in g ⁻¹' B,T x ∂ν)=0:=by
  have HU:univ∈labFutureEvents t:=⟨[],by simp,by simp,by ext x;simp [labFutureEvent]⟩
  have H:=h0 univ HU
  simp only [preimage_univ,Measure.restrict_univ] at H
  apply @MeasurableSpace.induction_on_inter LabTrajectory (labFuture t)
    (fun B _=>a*(∫x in f ⁻¹' B,R x ∂μ)+b*(∫x in g ⁻¹' B,T x ∂ν)=0)
    (labFutureEvents t) rfl (labFutureEvents_pi t) _ _ _ _ B hB
  · simp
  · exact h0
  · intro A hA I
    have ha:MeasurableSet A:=labFuture_le t A hA
    have hfA:MeasurableSet (f ⁻¹' A):=ha.preimage hf
    have hgA:MeasurableSet (g ⁻¹' A):=ha.preimage hg
    have E1:=integral_add_compl hfA hR
    have E2:=integral_add_compl hgA hT
    rw [Set.preimage_compl,Set.preimage_compl]
    linarith [congrArg (fun x:ℝ=>a*x) E1,congrArg (fun x:ℝ=>b*x) E2]
  · intro A hd hA I
    have hF:∀i,MeasurableSet (f ⁻¹' A i):=fun i=>(labFuture_le t _ (hA i)).preimage hf
    have hG:∀i,MeasurableSet (g ⁻¹' A i):=fun i=>(labFuture_le t _ (hA i)).preimage hg
    have hFd:Pairwise (Function.onFun Disjoint (fun i=>f ⁻¹' A i)):=fun i j h=> (hd h).preimage f
    have hGd:Pairwise (Function.onFun Disjoint (fun i=>g ⁻¹' A i)):=fun i j h=> (hd h).preimage g
    have HR:=hasSum_integral_iUnion hF hFd hR.integrableOn
    have HT:=hasSum_integral_iUnion hG hGd hT.integrableOn
    have HH:HasSum (fun i=>a*(∫x in f ⁻¹' A i,R x ∂μ)+b*(∫x in g ⁻¹' A i,T x ∂ν))
      (a*(∫x in ⋃i,f ⁻¹' A i,R x ∂μ)+b*(∫x in ⋃i,g ⁻¹' A i,T x ∂ν)):=
      (HR.mul_left a).add (HT.mul_left b)
    simp_rw [I] at HH
    rw [Set.preimage_iUnion,Set.preimage_iUnion]
    exact HH.unique hasSum_zero
#print axioms labFutureResidual_extend
end
end ASEP1D
