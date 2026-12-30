import ASEP1DArrowMeanErgodic
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 5000000
theorem orderArrowUpdate_QMP (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (u z:ℤ):
    Measure.QuasiMeasurePreserving (orderArrowUpdate · u z) (palmMeasure ρ hρ hρ1) (palmMeasure ρ hρ hρ1):=by
  let μ:=palmMeasure ρ hρ hρ1
  let T:=fun η=>orderArrowUpdate η u z
  have hT:=orderArrowUpdate_measurable u z
  refine ⟨hT,Measure.AbsolutelyContinuous.mk ?_⟩
  intro A hA h0
  rw [Measure.map_apply hT hA]
  have hAe:∀ᵐη∂μ,η∉A:=ae_iff.mpr (by simpa using h0)
  have hB(d:ℤ):Measure.QuasiMeasurePreserving T (μ.restrict (orderArrowBranch u z d)) μ:=by
    refine ⟨hT,?_⟩
    change Measure.map T (μ.restrict (orderArrowBranch u z d))≪μ
    rw [orderArrowBranch_law ρ hρ hρ1 u z d]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hAll:∀ᵐη∂μ,∀d:ℤ,η∈orderArrowBranch u z d→T η∉A:=ae_all_iff.mpr fun d=>
    (ae_restrict_iff' (orderArrowBranch_measurable u z d)).mp ((hB d).tendsto_ae.eventually hAe)
  have hFinal:∀ᵐη∂μ,T η∉A:=by
    filter_upwards [hAll,hAe,ae_rightOccupied ρ hρ hρ1,ae_leftOccupied ρ hρ hρ1] with η hη hη0 hr hl
    intro H
    by_cases hg:(palmOccupation η u=true∧palmOccupation η (u+z)=false)
    · exact hη (orderArrowShift (palmOccupation η) u z) ⟨⟨hr,hl⟩,hg.1,hg.2,rfl⟩ H
    · have e:T η=η:=if_neg hg
      rw [e] at H
      exact hη0 H
  simpa only [Set.mem_preimage,not_not] using ae_iff.mp hFinal

#print axioms orderArrowUpdate_QMP
end
end ASEP1D
