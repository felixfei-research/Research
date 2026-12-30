import ASEP1DPhysicalRankPermutationSupport
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def physicalRankBlock (u z:ℤ):Finset ℤ:=Finset.Icc (-(|u|+|z|)) (|u|+|z|)
def physicalRankCorrection (η:ℤ→Bool) (u z:ℤ) (F:(ℤ→Bool)→ℝ) (j:ℤ):ℝ:=
  (physicalLabelRank η u z j:ℝ)+F (orderReroot (orderArrowUpdate η u z) (physicalLabelRank η u z j))-
    ((j:ℝ)+F (orderReroot (orderArrowUpdate η u z) j))
def physicalRankFlux (η:ℤ→Bool) (u z:ℤ) (F:(ℤ→Bool)→ℝ) (j:ℤ):ℝ:=
  ∑i∈physicalRankBlock u z,if i≤j then physicalRankCorrection η u z F i else 0
theorem physicalRankCorrection_outsideBlock (η:ℤ→Bool) (u z:ℤ) (F:(ℤ→Bool)→ℝ) (j:ℤ)
    (h:j∉physicalRankBlock u z):physicalRankCorrection η u z F j=0:=by
  have H:|u|+|z| < |j|:=by unfold physicalRankBlock at h;rw [Finset.mem_Icc,←abs_le] at h;omega
  unfold physicalRankCorrection
  rw [physicalLabelRank_fixedFar η u z j H]
  ring
theorem physicalRankCorrection_outsideInterval (η:ℤ→Bool) (u z:ℤ) (F:(ℤ→Bool)→ℝ) (j:ℤ)
    (h:orderPosition η j<min u (u+z)∨max u (u+z)<orderPosition η j):
    physicalRankCorrection η u z F j=0:=by
  unfold physicalRankCorrection
  rw [physicalLabelRank_fixedOutside η u z j h]
  ring
theorem physicalRankBlock_preserved (η:ℤ→Bool) (hη:labTwoSided η) (u z:ℤ) (hz:z≠0)
    (hu:palmOccupation η u=true) (hv:palmOccupation η (u+z)=false) (j:ℤ):
    j∈physicalRankBlock u z↔physicalLabelRank η u z j∈physicalRankBlock u z:=by
  have hinj:=physicalLabelRank_injective η hη u z hz hu hv
  constructor
  · intro hj
    by_contra! H
    have Hfar:|u|+|z| < |physicalLabelRank η u z j|:=by unfold physicalRankBlock at H;rw [Finset.mem_Icc,←abs_le] at H;omega
    have he:=physicalLabelRank_fixedFar η u z (physicalLabelRank η u z j) Hfar
    have HJ:=hinj he
    exact H (HJ.symm ▸ hj)
  · intro hj
    by_contra! H
    have Hfar:|u|+|z| < |j|:=by unfold physicalRankBlock at H;rw [Finset.mem_Icc,←abs_le] at H;omega
    rw [physicalLabelRank_fixedFar η u z j Hfar] at hj
    exact H hj
theorem physicalRankCorrection_sum_zero (η:ℤ→Bool) (hη:labTwoSided η) (u z:ℤ) (hz:z≠0)
    (hu:palmOccupation η u=true) (hv:palmOccupation η (u+z)=false) (F:(ℤ→Bool)→ℝ):
    ∑j∈physicalRankBlock u z,physicalRankCorrection η u z F j=0:=by
  let H:=fun j:ℤ=>(j:ℝ)+F (orderReroot (orderArrowUpdate η u z) j)
  let σ:=physicalLabelRank η u z
  have hinj:=physicalLabelRank_injective η hη u z hz hu hv
  have hsurj:=physicalLabelRank_surjective η hη u z hz hu hv
  have HP:=physicalRankBlock_preserved η hη u z hz hu hv
  change ∑j∈physicalRankBlock u z,(H (σ j)-H j)=0
  rw [Finset.sum_sub_distrib,sub_eq_zero]
  apply Finset.sum_bij (fun j _=>σ j)
  · intro j hj;exact (HP j).mp hj
  · intro j hj k hk h;exact hinj h
  · intro k hk
    obtain ⟨j,hj⟩:=hsurj k
    exact ⟨j,(HP j).mpr (hj ▸ hk),hj⟩
  · intros;rfl
theorem physicalRankFlux_divergence (η:ℤ→Bool) (u z:ℤ) (F:(ℤ→Bool)→ℝ) (j:ℤ):
    physicalRankFlux η u z F j-physicalRankFlux η u z F (j-1)=physicalRankCorrection η u z F j:=by
  unfold physicalRankFlux
  rw [←Finset.sum_sub_distrib]
  have H(i:ℤ):(if i≤j then physicalRankCorrection η u z F i else 0)-(if i≤j-1 then physicalRankCorrection η u z F i else 0)=
      if i=j then physicalRankCorrection η u z F i else 0:=by split_ifs <;> first|omega|ring
  simp_rw [H]
  rw [Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · exact (physicalRankCorrection_outsideBlock η u z F j hj).symm
#print axioms physicalRankCorrection_outsideBlock
#print axioms physicalRankCorrection_outsideInterval
#print axioms physicalRankBlock_preserved
#print axioms physicalRankCorrection_sum_zero
#print axioms physicalRankFlux_divergence
end
end ASEP1D
