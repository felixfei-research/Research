import ASEPActualPalmMarkedInfiniteMarkov
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000

theorem actualPalmMarkedCylinderObservableMeasurable (F:actualPalmMarkedSubmodule):
    Measurable (fun u:ActualPalmMarkedState=>F.1 u):=by
  obtain ⟨V,hV⟩:=F.2
  let g:=fun a:(({x:Site//x∈V}→Bool)×ActualPalmCountRegister)=>F.1 (actualCylinderMaskExtend V a.1,a.2)
  let r:=fun u:ActualPalmMarkedState=>(actualPalmFiniteRestriction V u.1,u.2)
  have H:(fun u:ActualPalmMarkedState=>F.1 u)=g∘r:=by
    funext u
    exact hV u.1 _ u.2 (fun x hx=>by simp [r,actualPalmFiniteRestriction,actualCylinderMaskExtend,hx])
  rw [H]
  exact (Measurable.of_discrete (f:=g)).comp ((actualPalmFiniteRestrictionMeasurable V).comp measurable_fst |>.prodMk measurable_snd)

def actualPalmMarkedSupInclusion:actualPalmMarkedSubmodule→L[ℂ]actualPalmMarkedSupClosure:=
  actualPalmMarkedSubmodule.subtypeL.codRestrict _ (fun F=>actualPalmMarkedSubmodule.le_topologicalClosure F.2)

theorem actualPalmMarkedSupInclusionDense:DenseRange actualPalmMarkedSupInclusion:=by
  intro F
  have h:∀ε:ℝ,0<ε→∃G:actualPalmMarkedSubmodule,dist F (actualPalmMarkedSupInclusion G)<ε:=by
    intro ε hε
    have hF:F.1∈closure (↑actualPalmMarkedSubmodule:Set ActualPalmMarkedBoundedObservable):=by
      simpa only [actualPalmMarkedSupClosure,Submodule.topologicalClosure_coe] using F.2
    obtain ⟨G,hG,hFG⟩:=Metric.mem_closure_iff.mp hF ε hε
    exact ⟨⟨G,hG⟩,hFG⟩
  exact Metric.mem_closure_iff.mpr (fun ε hε=>by obtain ⟨G,hG⟩:=h ε hε;exact ⟨actualPalmMarkedSupInclusion G,⟨G,rfl⟩,hG⟩)

theorem actualPalmMarkedSupApproxSeq (F:actualPalmMarkedSupClosure):
    ∃G:ℕ→actualPalmMarkedSubmodule,Tendsto (fun n=>actualPalmMarkedSupInclusion (G n)) atTop (𝓝 F):=by
  have H:∀n:ℕ,∃G:actualPalmMarkedSubmodule,dist F (actualPalmMarkedSupInclusion G)<((n:ℝ)+1)⁻¹:=
    fun n=>Metric.denseRange_iff.mp actualPalmMarkedSupInclusionDense F _ (by positivity)
  choose G hG using H
  refine ⟨G,Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  have hl:Tendsto (fun n:ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨N,hN⟩:=eventually_atTop.mp (hl (Iio_mem_nhds hε))
  refine ⟨N,fun n hn=>?_⟩
  rw [dist_comm]
  exact (hG n).trans (hN n hn)

theorem actualPalmMarkedSupObservableMeasurable (F:actualPalmMarkedSupClosure):
    Measurable (fun u:ActualPalmMarkedState=>F.1 u):=by
  obtain ⟨G,hG⟩:=actualPalmMarkedSupApproxSeq F
  apply measurable_of_tendsto_metrizable (fun n=>actualPalmMarkedCylinderObservableMeasurable (G n))
  apply tendsto_pi_nhds.mpr
  intro u
  let E:actualPalmMarkedSupClosure→L[ℂ]ℂ:=(actualPalmMarkedBoundedEval u).comp actualPalmMarkedSupClosure.subtypeL
  exact (E.continuous.tendsto F).comp hG

#print axioms actualPalmMarkedCylinderObservableMeasurable
#print axioms actualPalmMarkedSupInclusionDense
#print axioms actualPalmMarkedSupApproxSeq
#print axioms actualPalmMarkedSupObservableMeasurable
end
end ASEPTwoPin
