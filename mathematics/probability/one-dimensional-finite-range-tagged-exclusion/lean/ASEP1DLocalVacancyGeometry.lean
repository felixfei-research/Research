import ASEP1DLocalAnchorRateEnergyOpen
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem orderPosition_rankBounds (η:ℤ→Bool) (j:ℤ):
    (0≤j→j≤orderPosition η j)∧(j≤0→ orderPosition η j≤j):=by
  cases j with
  | ofNat n=>
    constructor
    · intro _;exact orderPosition_positive_bound η n
    · intro h
      change (n:ℤ)≤0 at h
      have hn:n=0:=by omega
      subst n
      exact le_rfl
  | negSucc n=>
    constructor
    · intro h;omega
    · intro _;exact orderPosition_negative_bound η n
theorem localVacancy_geometry (η:ℤ→Bool) (hη:labTwoSided η) (L v:ℤ)
    (hL:0≤L) (hv:palmOccupation η v=false) (hV:|v|≤L) (h1:orderPosition η 1≤L):
    ∃k:ℤ,0<gapSequence η k∧gapSequence η 0+k.natAbs≤2*L.natAbs+1∧
        ∀j,min k 0<j→j≤max k 1→|orderPosition η j|≤L:=by
  have hVV:=abs_le.mp hV
  obtain ⟨k,hk,hk'⟩:=orderPosition_interval_cover η v
  have hklt:orderPosition η k<v:=by
    refine lt_of_le_of_ne hk ?_
    intro he
    have H:=orderPosition_occupied η hη.1 hη.2 k
    rw [he,hv] at H
    contradiction
  have hgap:=orderPosition_step η k
  have hgap0:=orderPosition_step η 0
  rw [orderPosition_zero,show (0:ℤ)+1=1 by norm_num,sub_zero] at hgap0
  have hm:=orderPosition_strictMono η
  have hkB:|k|≤L+1:=by
    rw [abs_le]
    constructor
    · by_contra! H
      have hK:k+1≤0:=by omega
      have hh:orderPosition η (k+1)≤k+1:=(orderPosition_rankBounds η (k+1)).2 hK
      omega
    · by_contra! H
      have hK:0≤k:=by omega
      have hh:k≤orderPosition η k:=(orderPosition_rankBounds η k).1 hK
      omega
  refine ⟨k,by omega,?_,?_⟩
  · have hn:(L.natAbs:ℤ)=L:=by omega
    have hkn:(k.natAbs:ℤ)=|k|:=by rw [Int.natCast_natAbs]
    omega
  · intro j hj hj'
    rw [abs_le]
    constructor
    · by_cases h:k≤0
      · have hJ:k+1≤j:=by omega
        have hh:orderPosition η (k+1)≤orderPosition η j:=hm.monotone hJ
        omega
      · have hJ:0≤j:=by omega
        have hh:=hm.monotone hJ
        rw [orderPosition_zero] at hh
        omega
    · by_cases h:k≤1
      · exact (hm.monotone (by omega:j≤1)).trans h1
      · have hh:orderPosition η j≤orderPosition η k:=hm.monotone (by omega)
        omega
#print axioms orderPosition_rankBounds
#print axioms localVacancy_geometry
end
end ASEP1D
