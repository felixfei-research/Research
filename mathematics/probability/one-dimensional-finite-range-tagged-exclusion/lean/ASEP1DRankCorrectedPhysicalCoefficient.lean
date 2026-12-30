import ASEP1DRankCorrectedPhysicalArrow
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem lineConfigCylinder_support (R:ℤ) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F):
    ∀η ξ:Site→Bool,(∀x∈lineCylinderWindow R,η x=ξ x)→F (lineConfig η)=F (lineConfig ξ):=by
  intro η ξ h
  apply hF
  intro x hx
  by_cases h0:x=0
  · simp [h0,palmOccupation]
  · unfold palmOccupation
    rw [if_neg h0,if_neg h0]
    apply h
    exact Finset.mem_map.mpr ⟨squeeze x,Finset.mem_image.mpr ⟨x,Finset.mem_Icc.mpr (abs_le.mp hx),rfl⟩,rfl⟩
def rankCorrectedLineCoefficient (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (F:(ℤ→Bool)→ℝ) (η:ℤ→Bool):ℝ:=
  ∑z∈S,p z*∑a∈Finset.Icc (-(R+L)) (R+L),(rankCorrectedLocal F a z η)^2
theorem rankCorrectedCoefficient_line (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (R L:ℤ) (hR:0≤R) (hL:0≤L)
    (hZ:∀z∈S,|z|≤L) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    rankCorrectedCoefficient S p (F ∘ lineConfig) (lineCylinderWindow R) u=
      rankCorrectedLineCoefficient S p R L F (lineConfig u.1):=by
  unfold rankCorrectedCoefficient rankCorrectedLineCoefficient
  change (∑z∈S.map lineEmbedding,_) = _
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro z hz
  have hz0:z≠0:=fun h=>hS (h▸hz)
  change embeddedRate p (lineSite z)*_ = _
  rw [embeddedRate_line]
  congr 1
  let V:=rankStepSupport S∪lineCylinderWindow R
  let A:=actualPalmBulkAffectedSites V (lineSite z)
  let B:Finset ℤ:=(Finset.Icc (-(R+L)) (R+L)).erase 0
  let g:=fun x:Site=>(rankCorrectedStep S (F ∘ lineConfig) u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,some x) u))^2
  have hzero:(0:ℤ)∈Finset.Icc (-(R+L)) (R+L):=Finset.mem_Icc.mpr (by omega)
  change (∑x∈A,g x)+(rankCorrectedStep S (F ∘ lineConfig) u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,none) u))^2=_
  rw [←Finset.sum_erase_add _ _ hzero,rankCorrectedStep_tag S z hz hz0 F u]
  change (∑x∈A,g x)+(rankCorrectedLocal F 0 z (lineConfig u.1))^2=
    (∑a∈B,(rankCorrectedLocal F a z (lineConfig u.1))^2)+(rankCorrectedLocal F 0 z (lineConfig u.1))^2
  congr 1
  have hB:∀x∈B.map lineEmbedding,g x=(rankCorrectedLocal F x.1 z (lineConfig u.1))^2:=by
    intro x hx
    obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hx
    have ha0:a≠0:=(Finset.mem_erase.mp ha).1
    change (rankCorrectedStep S (F ∘ lineConfig) u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,some (lineSite a)) u))^2=(rankCorrectedLocal F a z (lineConfig u.1))^2
    rw [rankCorrectedStep_bulk S z a hz hz0 ha0 F u]
  have hOut:∀x∉A,g x=0:=by
    intro x hx
    have H:=asepFiniteRangeMarkedBulkOutsideSupport (embeddedSupport S) V
      (fun v=>(((rankCorrectedStep S (F ∘ lineConfig) u v)^2:ℝ):ℂ))
      (rankCorrectedStep_support S (F ∘ lineConfig) (lineCylinderWindow R) (lineConfigCylinder_support R F hF) u)
      (lineSite z) x hx u
    have h0:rankCorrectedStep S (F ∘ lineConfig) u u=0:=by unfold rankCorrectedStep;rw [rankStepTest_self];ring
    rw [h0,zero_pow (by norm_num:2≠0),Complex.ofReal_zero,sub_zero] at H
    exact_mod_cast H
  have hOutB:∀x∉B.map lineEmbedding,g x=0:=by
    intro x hx
    obtain ⟨a,b⟩:=x
    by_cases hb:b=0
    · subst b
      by_cases ha:a=0
      · subst a
        change (rankCorrectedStep S (F ∘ lineConfig) u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,some (lineSite 0)) u))^2=0
        rw [rankCorrectedStep_bulkZero S z hz hz0 F u];norm_num
      · have hFar:R+L< |a|:=by
          by_contra! H
          exact hx (Finset.mem_map.mpr ⟨a,Finset.mem_erase.mpr ⟨ha,Finset.mem_Icc.mpr (abs_le.mp H)⟩,rfl⟩)
        change (rankCorrectedStep S (F ∘ lineConfig) u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,some (lineSite a)) u))^2=0
        rw [rankCorrectedStep_bulk S z a hz hz0 ha F u,rankCorrectedLocal_far F R hR hF a z (by linarith [hZ z hz])]
        norm_num
    · unfold g;rw [rankCorrectedStep_offline S z a b hb F u];norm_num
  calc
    _=∑x∈A∪B.map lineEmbedding,g x:=Finset.sum_subset (Finset.subset_union_left) (fun x hx hnot=>hOut x hnot)
    _=∑x∈B.map lineEmbedding,g x:=(Finset.sum_subset (Finset.subset_union_right) (fun x hx hnot=>hOutB x hnot)).symm
    _=_:=by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro a ha
      exact hB _ (Finset.mem_map.mpr ⟨a,ha,rfl⟩)
#print axioms lineConfigCylinder_support
#print axioms rankCorrectedCoefficient_line
end
end ASEP1D
