import ASEP1DActualCrossedPairEnergy
import ASEP1DMarkedOrderArrowRankRelation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem rankNonzero_crossesOrigin (ζ:ℤ→Bool) (u z:ℤ) (hr:ordinaryRankIncrement ζ 0 u z≠0):
    min u (u+z)≤0∧0≤max u (u+z):=by
  by_contra! H
  have hu:u≠0:=by omega
  apply hr
  unfold ordinaryRankIncrement jumpCurrent leftIndicator
  rw [if_neg (Ne.symm hu)]
  have HO:0<min u (u+z)∨max u (u+z)<0:=by omega
  rcases HO with H|H
  · rw [if_neg (by omega:¬u≤0),if_neg (by omega:¬u+z≤0)]
    norm_num
  · rw [if_pos (by omega:u≤0),if_pos (by omega:u+z≤0)]
    norm_num
theorem orderArrowShift_inside (ζ:ℤ→Bool) (u z:ℤ) (h:min u (u+z)≤0∧0≤max u (u+z)):
    min u (u+z)≤orderArrowShift ζ u z∧orderArrowShift ζ u z≤max u (u+z):=by
  unfold orderArrowShift
  rw [if_neg (by omega:¬(0<min u (u+z)∨max u (u+z)<0))]
  split_ifs with hC
  · exact Finset.mem_Icc.mp (Classical.choose_spec hC).1
  · exact h
theorem markedRank_postCrossedGeometry (η:ℤ→Bool) (hη:labTwoSided η) (u z:ℤ) (hz:z≠0)
    (hu:palmOccupation η u=true) (hv:palmOccupation η (u+z)=false)
    (hr:ordinaryRankIncrement (palmOccupation η) 0 u z≠0):
    let r:=ordinaryRankIncrement (palmOccupation η) 0 u z
    let d:=orderArrowShift (palmOccupation η) u z
    let θ:=orderArrowUpdate η u z
    |u|≤|z| ∧ |r|≤|z| ∧
      ∀j,min 0 r≤j→j<max 0 r→min u (u+z)-d≤orderPosition θ j∧orderPosition θ (j+1)≤max u (u+z)-d:=by
  dsimp only
  let ζ:=palmOccupation η
  let r:=ordinaryRankIncrement ζ 0 u z
  let d:=orderArrowShift ζ u z
  let θ:=orderArrowUpdate η u z
  let y:=if u=0 then z else 0
  have hO:=rankNonzero_crossesOrigin ζ u z hr
  have hd:=orderArrowShift_inside ζ u z hO
  have hy: min u (u+z)≤y∧y≤max u (u+z):=by unfold y;split_ifs <;> omega
  obtain ⟨hyO,hyLabel⟩:=physicalTagNewRank_label η u z hz hu hv
  have ht:=orderArrowUpdate_label_at η hη u z y r hu hv hyO hyLabel
  change d+orderPosition θ r=y at ht
  have h0:=orderPosition_zero θ
  have HM:=orderPosition_strictMono θ
  change |u|≤|z| ∧ |r|≤|z| ∧
      ∀j,min 0 r≤j→j<max 0 r→min u (u+z)-d≤orderPosition θ j∧orderPosition θ (j+1)≤max u (u+z)-d
  refine ⟨?_,?_,?_⟩
  · rw [abs_le]
    by_cases hZ:0≤z
    · rw [abs_of_nonneg hZ];omega
    · rw [abs_of_nonpos (by omega:z≤0)];omega
  · have H:=orderPosition_rankBounds θ r
    have hlen:max u (u+z)-min u (u+z)=|z|:=by
      by_cases hZ:0≤z
      · rw [abs_of_nonneg hZ];omega
      · rw [abs_of_nonpos (by omega:z≤0)];omega
    rw [abs_le]
    constructor
    · by_cases h:r≤0
      · have HH:=H.2 h
        omega
      · omega
    · by_cases h:0≤r
      · have HH:=H.1 h
        omega
      · omega
  · intro j hj hj'
    by_cases h:0≤r
    · have hJ:0≤j:=by omega
      have hJ':j+1≤r:=by omega
      have H1:=HM.monotone hJ
      have H2:=HM.monotone hJ'
      omega
    · have hJ:r≤j:=by omega
      have hJ':j+1≤0:=by omega
      have H1:=HM.monotone hJ
      have H2:=HM.monotone hJ'
      omega
#print axioms rankNonzero_crossesOrigin
#print axioms orderArrowShift_inside
#print axioms markedRank_postCrossedGeometry
end
end ASEP1D
