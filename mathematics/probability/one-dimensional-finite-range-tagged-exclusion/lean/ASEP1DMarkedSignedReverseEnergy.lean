import ASEP1DMarkedSignedSimulationEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2200000
def markedReverseSource (u z:ℤ):ℤ:=if u=0 then 0 else u+z
theorem markedTagReverseCost (z:ℤ) (hz:z≠0) (F:(ℤ→Bool)→ℝ) (η:ℤ→Bool):
    markedArrowCost 0 (-z) F (η ∘ taggedArrowPermutation z hz)=markedArrowCost 0 z F η:=by
  let P:=taggedArrowPermutation z hz
  have hIndex:physicalTagIndex z (squeeze (-z))=squeeze z:=by
    unfold physicalTagIndex
    rw [unsqueeze_squeeze _ (neg_ne_zero.mpr hz),if_pos rfl]
  have hOcc:(η ∘ P) (squeeze (-z))=η (squeeze z):=by
    change η (physicalTagIndex z (squeeze (-z)))=_
    rw [hIndex]
  by_cases h:η (squeeze z)=false
  · have h':(η ∘ P) (squeeze (-z))=false:=hOcc.trans h
    have E:tagUpdate (-z) (η ∘ P)=η:=by
      rw [tagUpdate_gatedPerm (-z) (neg_ne_zero.mpr hz) _ h']
      ext x
      simp only [Function.comp_apply]
      change η (physicalTagIndex z (physicalTagIndex (-z) x))=η x
      rw [show physicalTagIndex z (physicalTagIndex (-z) x)=x by simpa using physicalTagIndex_inverse (-z) x (neg_ne_zero.mpr hz)]
    change (F (tagUpdate (-z) (η ∘ P))-F (η ∘ P))^2=(F (tagUpdate z η)-F η)^2
    rw [E,tagUpdate_gatedPerm z hz η h]
    change (F η-F (η ∘ P))^2=(F (η ∘ P)-F η)^2
    ring
  · have hg:η (squeeze z)=true:=by cases H:η (squeeze z) <;> simp_all
    have hg':(η ∘ P) (squeeze (-z))=true:=hOcc.trans hg
    have H1:tagUpdate z η=η:=by ext x;simp [tagUpdate,hg]
    have H2:tagUpdate (-z) (η ∘ P)=η ∘ P:=by
      funext x
      unfold tagUpdate
      rw [hg']
      rfl
    change (F (tagUpdate (-z) (η ∘ P))-F (η ∘ P))^2=(F (tagUpdate z η)-F η)^2
    rw [H1,H2]
    ring
theorem markedBulkReverseCost (u z:ℤ) (hz:z≠0) (hu:u≠0) (hv:u+z≠0) (F:(ℤ→Bool)→ℝ) (η:ℤ→Bool):
    markedArrowCost (u+z) (-z) F (η ∘ Equiv.swap (squeeze u) (squeeze (u+z)))=markedArrowCost u z F η:=by
  let P:=Equiv.swap (squeeze u) (squeeze (u+z))
  have hu':u≠ -z:=by omega
  have hv':u+z≠ - -z:=by omega
  have hG:bulkGate (-z) (u+z) (η ∘ P)=bulkGate z u η:=by
    unfold bulkGate
    rw [if_neg (by omega:¬(u+z=0∨u+z= - -z)),if_neg (by omega:¬(u=0∨u= -z))]
    simp [P,show u+z+ -z=u by ring]
  by_cases h:bulkGate z u η=true
  · have h':bulkGate (-z) (u+z) (η ∘ P)=true:=hG.trans h
    have E:bulkUpdate (-z) (u+z) (η ∘ P)=η:=by
      rw [bulkUpdate_gatedPerm (-z) (u+z) _ h']
      ext x
      simp [P,show u+z+ -z=u by ring,Equiv.swap_comm (squeeze (u+z)) (squeeze u)]
    unfold markedArrowCost markedArrowUpdate
    rw [if_neg hu,if_neg hv,E,bulkUpdate_gatedPerm z u η h]
    change (F η-F (η ∘ P))^2=(F (η ∘ P)-F η)^2
    ring
  · have hg:bulkGate z u η=false:=by cases H:bulkGate z u η <;> simp_all
    have hg':bulkGate (-z) (u+z) (η ∘ P)=false:=hG.trans hg
    have H1:bulkUpdate z u η=η:=by ext x;simp [bulkUpdate,hg]
    have H2:bulkUpdate (-z) (u+z) (η ∘ P)=η ∘ P:=by ext x;simp [bulkUpdate,hg']
    unfold markedArrowCost markedArrowUpdate
    rw [if_neg hu,if_neg hv,H1,H2]
    change (F (η ∘ P)-F (η ∘ P))^2=(F η-F η)^2
    ring
theorem markedReverseEnergy_bound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (u z:ℤ) (hz:z≠0)
    (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (M:ℝ) (hM:∀η,|F η|≤M):
    (∫η,markedArrowCost u z F η ∂palmMeasure ρ hρ hρ1)≤
    ∫η,markedArrowCost (markedReverseSource u z) (-z) F η ∂palmMeasure ρ hρ hρ1:=by
  let μ:=palmMeasure ρ hρ hρ1
  have hP(E:ℤ≃ℤ):MeasurePreserving (fun η:ℤ→Bool=>η ∘ E) μ μ:=
    ⟨linePermutation_measurable _,linePermutation_preservesPalm ρ hρ hρ1 _⟩
  have hCost (a b:ℤ) (E:ℤ≃ℤ):(∫η,markedArrowCost a b F (η ∘ E) ∂μ)=∫η,markedArrowCost a b F η ∂μ:=by
    rw [←integral_map (hP E).measurable.aemeasurable (markedArrowCost_measurable a b F hF).stronglyMeasurable.aestronglyMeasurable,(hP E).map_eq]
  by_cases hu:u=0
  · subst u
    rw [markedReverseSource,if_pos rfl,←hCost 0 (-z) (taggedArrowPermutation z hz)]
    exact le_of_eq (integral_congr_ae (Eventually.of_forall fun η=>(markedTagReverseCost z hz F η).symm))
  · rw [markedReverseSource,if_neg hu]
    by_cases hv:u+z=0
    · have h0:∀η,markedArrowCost u z F η=0:=by
        intro η
        have H:η∉orderArrowGateSet u z:=by intro H;have H1:=H.2;rw [hv] at H1;simp [palmOccupation] at H1
        unfold markedArrowCost
        rw [markedArrow_rejected η u z hz H,sub_self,zero_pow (by norm_num)]
      simp_rw [h0]
      rw [integral_zero]
      exact integral_nonneg fun _=>sq_nonneg _
    · rw [←hCost (u+z) (-z) (Equiv.swap (squeeze u) (squeeze (u+z)))]
      exact le_of_eq (integral_congr_ae (Eventually.of_forall fun η=>(markedBulkReverseCost u z hz hu hv F η).symm))
#print axioms markedTagReverseCost
#print axioms markedBulkReverseCost
#print axioms markedReverseEnergy_bound
end
end ASEP1D
