import ASEP1DActualRankFluxGenerator
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def markedRankLocal (η:ℤ→Bool) (u z:ℤ):ℝ:=
  if η∈orderArrowGateSet u z then (ordinaryRankIncrement (palmOccupation η) 0 u z:ℝ) else 0
def markedEnvGenerator (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (F:(ℤ→Bool)→ℝ) (η:ℤ→Bool):ℝ:=
  ∑z∈S,p z*∑u∈Finset.Icc (-(R+L)) (R+L),(F (markedArrowUpdate u z η)-F η)
theorem markedRankLocal_split (η:ℤ→Bool) (u z:ℤ) (hz:z≠0):
    markedRankLocal η u z=
      (if u=0 then (if η (squeeze z)=false then (relTagRankIncrement η z:ℝ) else 0) else 0)+
      (if bulkGate z u η then (relBulkRankIncrement u z:ℝ) else 0):=by
  by_cases hu:u=0
  · subst u
    have H:η∈orderArrowGateSet 0 z↔η (squeeze z)=false:=by simp [orderArrowGateSet,palmOccupation,hz]
    simp [markedRankLocal,H,bulkGate,ordinaryRankIncrement,relTagRankIncrement]
  · have H:η∈orderArrowGateSet u z↔bulkGate z u η=true:=by
      unfold orderArrowGateSet bulkGate
      simp only [Set.mem_setOf_eq]
      by_cases hV:u= -z
      · have he:u+z=0:=by omega
        simp [hV,he,palmOccupation]
      · have he:u+z≠0:=by omega
        simp [hu,hV,palmOccupation,he]
    simp [markedRankLocal,H,hu,ordinaryRankIncrement,Ne.symm hu,relBulkRankIncrement]
theorem rankDrift_arrowSum (S:Finset ℤ) (p:ℤ→ℝ) (hS0:0∉S) (η:ℤ→Bool):
    rankDrift S p η=∑z∈S,p z*∑u∈orderShiftRange z,markedRankLocal η u z:=by
  unfold rankDrift rankTagDrift rankBulkDrift
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  have hz0:z≠0:=fun h=>hS0 (h ▸ hz)
  simp_rw [markedRankLocal_split η _ z hz0,Finset.sum_add_distrib,mul_add]
  have H:(0:ℤ)∈orderShiftRange z:=by unfold orderShiftRange;rw [Finset.mem_Icc];have HZ:=abs_nonneg z;omega
  rw [Finset.sum_ite_eq',if_pos H]
  rfl
theorem gatedPhysicalRankCorrection_zero_eq (η:ℤ→Bool) (hη:labTwoSided η) (u z:ℤ) (hz:z≠0) (F:(ℤ→Bool)→ℝ):
    gatedPhysicalRankCorrection η u z F 0=markedRankLocal η u z+F (markedArrowUpdate u z η)-F (orderArrowUpdate η u z):=by
  unfold gatedPhysicalRankCorrection markedRankLocal
  split_ifs with H
  · unfold physicalRankCorrection physicalLabelRank
    rw [orderPosition_zero,zero_add,orderReroot_zero,←markedOrderArrow_rankRelation η hη u z hz H.1 H.2]
    push_cast
    ring
  · rw [markedArrow_rejected η u z hz H]
    have he:orderArrowUpdate η u z=η:=by unfold orderArrowUpdate;exact if_neg H
    rw [he]
    ring
theorem actualRankFlux_identity_local (S:Finset ℤ) (p:ℤ→ℝ) (hS0:0∉S) (η:ℤ→Bool) (hη:labTwoSided η) (F:(ℤ→Bool)→ℝ):
    rankDrift S p η+∑z∈S,p z*∑u∈orderShiftRange z,(F (markedArrowUpdate u z η)-F (orderArrowUpdate η u z))=
      actualRankFlux S p F η-actualRankFlux S p F (orderReroot η (-1)):=by
  unfold actualRankFlux
  rw [rankDrift_arrowSum S p hS0 η,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  have hz0:z≠0:=fun h=>hS0 (h ▸ hz)
  rw [actualRankFlux_previous η hη z hz0 F,←mul_sub,←mul_add,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  rw [show (-1:ℤ)=0-1 by norm_num,gatedPhysicalRankFlux_divergence,gatedPhysicalRankCorrection_zero_eq η hη u z hz0 F]
  ring
theorem actualRankFlux_identity (S:Finset ℤ) (p:ℤ→ℝ) (hS0:0∉S) (L R:ℤ) (hR:0≤R) (hZ:∀z∈S,|z|≤L)
    (η:ℤ→Bool) (hη:labTwoSided η) (F:(ℤ→Bool)→ℝ):
    rankDrift S p η+(markedEnvGenerator S p R L F η-orderEnvGenerator S p R L F η)=
      actualRankFlux S p F η-actualRankFlux S p F (orderReroot η (-1)):=by
  rw [←actualRankFlux_identity_local S p hS0 η hη F]
  congr 1
  unfold markedEnvGenerator orderEnvGenerator
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  have hz0:z≠0:=fun h=>hS0 (h ▸ hz)
  rw [←mul_sub,←Finset.sum_sub_distrib]
  congr 1
  calc
    _=∑u∈Finset.Icc (-(R+L)) (R+L),(F (markedArrowUpdate u z η)-F (orderArrowUpdate η u z)):=by
      apply Finset.sum_congr rfl;intros;ring
    _=_:=by
      symm
      apply Finset.sum_subset
      · intro u hu;unfold orderShiftRange at hu;rw [Finset.mem_Icc] at hu ⊢;have H:=hZ z hz;omega
      · intro u hu hn
        have H:|z| < |u|:=by unfold orderShiftRange at hn;rw [Finset.mem_Icc,←abs_le] at hn;omega
        rw [markedRestore_far η hη u z hz0 H,sub_self]
#print axioms markedRankLocal_split
#print axioms rankDrift_arrowSum
#print axioms gatedPhysicalRankCorrection_zero_eq
#print axioms actualRankFlux_identity_local
#print axioms actualRankFlux_identity
end
end ASEP1D
