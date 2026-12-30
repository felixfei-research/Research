import ASEP1DThreeStepPalmEnergy
import ASEP1DOrderArrowBranchLaw

import ASEP1DMarkedArrowEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def tagVacancyPatternRight:Set (ℤ→Bool):={η|labTwoSided η∧palmOccupation η 1=true∧palmOccupation η 2=false}
def tagVacancyPatternLeft:Set (ℤ→Bool):={η|labTwoSided η∧palmOccupation η 1=true∧palmOccupation η (-1)=false}
def adjacentAnchorCost (F:(ℤ→Bool)→ℝ) (η:ℤ→Bool):ℝ:=(F (orderReroot η 1)-F η)^2
theorem tagVacancyPatternRight_measurable:MeasurableSet tagVacancyPatternRight:=by
  unfold tagVacancyPatternRight
  have H:MeasurableSet {η:ℤ→Bool|η (squeeze 1)=true}:=(measurableSet_singleton _).preimage (measurable_pi_apply _)
  have H2:MeasurableSet {η:ℤ→Bool|η (squeeze 2)=false}:=(measurableSet_singleton _).preimage (measurable_pi_apply _)
  exact labTwoSided_measurable.inter (H.inter H2)
theorem tagVacancyPatternLeft_measurable:MeasurableSet tagVacancyPatternLeft:=by
  unfold tagVacancyPatternLeft
  have H:MeasurableSet {η:ℤ→Bool|η (squeeze 1)=true}:=(measurableSet_singleton _).preimage (measurable_pi_apply _)
  have H2:MeasurableSet {η:ℤ→Bool|η (squeeze (-1))=false}:=(measurableSet_singleton _).preimage (measurable_pi_apply _)
  exact labTwoSided_measurable.inter (H.inter H2)
theorem adjacentAnchorCost_measurable (F:(ℤ→Bool)→ℝ) (hF:Measurable F):Measurable (adjacentAnchorCost F):=
  ((hF.comp (orderReroot_variable_measurable id (fun _=>1) measurable_id measurable_const)).sub hF).pow_const 2
theorem adjacentAnchorCost_bound (F:(ℤ→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C) (η:ℤ→Bool):
    0≤adjacentAnchorCost F η∧adjacentAnchorCost F η≤(2*C)^2:=by
  unfold adjacentAnchorCost
  constructor
  · positivity
  · have H:|F (orderReroot η 1)-F η|≤2*C:=(abs_sub _ _).trans (by linarith [hC (orderReroot η 1),hC η])
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2
theorem tagVacancyLoopRight_energy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    (∫η in tagVacancyPatternRight,adjacentAnchorCost F η ∂palmMeasure ρ hρ hρ1)≤3*((∫η,markedArrowCost 0 2 F η ∂palmMeasure ρ hρ hρ1)+
      (∫η,markedArrowCost (-1) (-1) F η ∂palmMeasure ρ hρ hρ1)+(∫η,markedArrowCost 0 (-1) F η ∂palmMeasure ρ hρ hρ1)):=by
  let e1:=taggedArrowPermutation 2 (by norm_num)
  let e2:=e1.trans (Equiv.swap (squeeze (-1)) (squeeze (-1+(-1)))) -- composition order corrected below
  let e:= (Equiv.swap (squeeze (-1)) (squeeze (-1+(-1)))).trans e1
  apply threeStepPalmEnergy_bound ρ hρ hρ1 tagVacancyPatternRight tagVacancyPatternRight_measurable e1 e
    (adjacentAnchorCost F) (markedArrowCost 0 2 F) (markedArrowCost (-1) (-1) F) (markedArrowCost 0 (-1) F)
    (adjacentAnchorCost_measurable F hF) (markedArrowCost_measurable _ _ F hF) (markedArrowCost_measurable _ _ F hF) (markedArrowCost_measurable _ _ F hF)
    (fun η=>(adjacentAnchorCost_bound F C hC η).1) (fun η=>(markedArrowCost_bound _ _ F C hC η).1) (fun η=>(markedArrowCost_bound _ _ F C hC η).1) (fun η=>(markedArrowCost_bound _ _ F C hC η).1)
    ((2*C)^2) (fun η=>(adjacentAnchorCost_bound F C hC η).2) (fun η=>(markedArrowCost_bound _ _ F C hC η).2) (fun η=>(markedArrowCost_bound _ _ F C hC η).2) (fun η=>(markedArrowCost_bound _ _ F C hC η).2)
  intro η hη
  obtain ⟨hI,h1,h2⟩:=hη
  obtain ⟨ha,hb,hc,hfin⟩:=tagVacancyLoopRight η hI h1 h2
  have he1:η∘e1=tagUpdate 2 η:=(tagUpdate_gatedPerm 2 (by norm_num) η ha).symm
  have he2:η∘e=bulkUpdate (-1) (-1) (tagUpdate 2 η):=by
    rw [bulkUpdate_gatedPerm _ _ _ hb,←he1]
    rfl
  unfold adjacentAnchorCost markedArrowCost markedArrowUpdate
  rw [he1,he2,←hfin]
  simp only [if_pos rfl,show (-1:ℤ)≠0 by norm_num,if_false]
  let x:=F (tagUpdate 2 η)-F η
  let y:=F (bulkUpdate (-1) (-1) (tagUpdate 2 η))-F (tagUpdate 2 η)
  let z:=F (tagUpdate (-1) (bulkUpdate (-1) (-1) (tagUpdate 2 η)))-F (bulkUpdate (-1) (-1) (tagUpdate 2 η))
  have H:(x+y+z)^2≤3*(x^2+y^2+z^2):=by nlinarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (x-z)]
  calc
    _=(x+y+z)^2:=by unfold x y z;ring
    _≤_:=H
#print axioms tagVacancyPatternRight_measurable
#print axioms tagVacancyPatternLeft_measurable
#print axioms adjacentAnchorCost_measurable
#print axioms adjacentAnchorCost_bound
#print axioms tagVacancyLoopRight_energy
end
end ASEP1D
