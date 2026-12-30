import ASEP1DTaggedVacancyLoopEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem tagVacancyLoopLeft_energy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    (∫η in tagVacancyPatternLeft,adjacentAnchorCost F η ∂palmMeasure ρ hρ hρ1)≤3*((∫η,markedArrowCost 1 (-2) F η ∂palmMeasure ρ hρ hρ1)+
      (∫η,markedArrowCost 0 1 F η ∂palmMeasure ρ hρ hρ1)+(∫η,markedArrowCost (-2) 1 F η ∂palmMeasure ρ hρ hρ1)):=by
  let e1:=Equiv.swap (squeeze 1) (squeeze (1+(-2)))
  let e:=(taggedArrowPermutation 1 (by norm_num)).trans e1
  apply threeStepPalmEnergy_bound ρ hρ hρ1 tagVacancyPatternLeft tagVacancyPatternLeft_measurable e1 e
    (adjacentAnchorCost F) (markedArrowCost 1 (-2) F) (markedArrowCost 0 1 F) (markedArrowCost (-2) 1 F)
    (adjacentAnchorCost_measurable F hF) (markedArrowCost_measurable _ _ F hF) (markedArrowCost_measurable _ _ F hF) (markedArrowCost_measurable _ _ F hF)
    (fun η=>(adjacentAnchorCost_bound F C hC η).1) (fun η=>(markedArrowCost_bound _ _ F C hC η).1) (fun η=>(markedArrowCost_bound _ _ F C hC η).1) (fun η=>(markedArrowCost_bound _ _ F C hC η).1)
    ((2*C)^2) (fun η=>(adjacentAnchorCost_bound F C hC η).2) (fun η=>(markedArrowCost_bound _ _ F C hC η).2) (fun η=>(markedArrowCost_bound _ _ F C hC η).2) (fun η=>(markedArrowCost_bound _ _ F C hC η).2)
  intro η hη
  obtain ⟨hI,h1,h2⟩:=hη
  obtain ⟨ha,hb,hc,hfin⟩:=tagVacancyLoopLeft η hI h1 h2
  have he1:η∘e1=bulkUpdate (-2) 1 η:=(bulkUpdate_gatedPerm _ _ η ha).symm
  have he2:η∘e=tagUpdate 1 (bulkUpdate (-2) 1 η):=by
    rw [tagUpdate_gatedPerm 1 (by norm_num) _ hb,←he1]
    rfl
  unfold adjacentAnchorCost markedArrowCost markedArrowUpdate
  rw [he1,he2,←hfin]
  simp only [show (1:ℤ)≠0 by norm_num,show (-2:ℤ)≠0 by norm_num,if_false]
  let x:=F (bulkUpdate (-2) 1 η)-F η
  let y:=F (tagUpdate 1 (bulkUpdate (-2) 1 η))-F (bulkUpdate (-2) 1 η)
  let z:=F (bulkUpdate 1 (-2) (tagUpdate 1 (bulkUpdate (-2) 1 η)))-F (tagUpdate 1 (bulkUpdate (-2) 1 η))
  have H:(x+y+z)^2≤3*(x^2+y^2+z^2):=by nlinarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (x-z)]
  calc
    _=(x+y+z)^2:=by unfold x y z;ring
    _≤_:=H
#print axioms tagVacancyLoopLeft_energy
end
end ASEP1D
