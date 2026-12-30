import ASEP1DLabShortPairAdjoint
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem lineProductCylinderExt (μ ν:Measure ((ℤ→Bool)×(ℤ→Bool))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h:∀A B: Set (ℤ→Bool),LineCylinderSet A→LineCylinderSet B→μ (A×ˢ B)=ν (A×ˢ B)):μ=ν:=by
  have h1:∀A B:Set (ℤ→Bool),LineCylinderSet A→MeasurableSet B→μ (A×ˢ B)=ν (A×ˢ B):=by
    intro A B hA hB
    have hmA:=lineCylinderSet_measurable A hA
    let μ':Measure (ℤ→Bool):=Measure.map Prod.snd (μ.restrict (Prod.fst ⁻¹' A))
    let ν':Measure (ℤ→Bool):=Measure.map Prod.snd (ν.restrict (Prod.fst ⁻¹' A))
    haveI:IsFiniteMeasure μ':=Measure.isFiniteMeasure_map _ _
    have hEq:μ'=ν':=by
      apply lineCylinderFiniteMeasureExt
      intro U hU
      have hmU:=lineCylinderSet_measurable U hU
      unfold μ' ν'
      rw [Measure.map_apply measurable_snd hmU,Measure.map_apply measurable_snd hmU,
        Measure.restrict_apply (measurable_snd hmU),Measure.restrict_apply (measurable_snd hmU)]
      have he:Prod.snd ⁻¹' U∩Prod.fst ⁻¹' A=A×ˢ U:=by ext x;simp [and_comm]
      rw [he];exact h _ _ hA hU
    have H:=congrArg (fun ω:Measure (ℤ→Bool)=>ω B) hEq
    dsimp only at H
    unfold μ' ν' at H
    rw [Measure.map_apply measurable_snd hB,Measure.map_apply measurable_snd hB,
      Measure.restrict_apply (measurable_snd hB),Measure.restrict_apply (measurable_snd hB)] at H
    have he:Prod.snd ⁻¹' B∩Prod.fst ⁻¹' A=A×ˢ B:=by ext x;simp [and_comm]
    rwa [he] at H
  apply Measure.ext_prod
  intro A B hA hB
  let μ':Measure (ℤ→Bool):=Measure.map Prod.fst (μ.restrict (Prod.snd ⁻¹' B))
  let ν':Measure (ℤ→Bool):=Measure.map Prod.fst (ν.restrict (Prod.snd ⁻¹' B))
  haveI:IsFiniteMeasure μ':=Measure.isFiniteMeasure_map _ _
  have hEq:μ'=ν':=by
    apply lineCylinderFiniteMeasureExt
    intro U hU
    have hmU:=lineCylinderSet_measurable U hU
    unfold μ' ν'
    rw [Measure.map_apply measurable_fst hmU,Measure.map_apply measurable_fst hmU,
      Measure.restrict_apply (measurable_fst hmU),Measure.restrict_apply (measurable_fst hmU)]
    have he:Prod.fst ⁻¹' U∩Prod.snd ⁻¹' B=U×ˢ B:=by ext x;simp
    rw [he];exact h1 _ _ hU hB
  have H:=congrArg (fun ω:Measure (ℤ→Bool)=>ω A) hEq
  dsimp only at H
  unfold μ' ν' at H
  rw [Measure.map_apply measurable_fst hA,Measure.map_apply measurable_fst hA,
    Measure.restrict_apply (measurable_fst hA),Measure.restrict_apply (measurable_fst hA)] at H
  have he:Prod.fst ⁻¹' A∩Prod.snd ⁻¹' B=A×ˢ B:=by ext x;simp
  rwa [he] at H
#print axioms lineProductCylinderExt
end
end ASEP1D
