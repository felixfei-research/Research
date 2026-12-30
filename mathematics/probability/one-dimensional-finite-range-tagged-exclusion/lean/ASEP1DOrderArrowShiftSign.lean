import ASEP1DCentralGapIncrement
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem occupationInt_nonneg (ζ:ℤ→Bool) (x:ℤ):0≤occupationInt ζ x:=by unfold occupationInt;split_ifs <;> omega
theorem orderArrowShift_nonneg (ζ:ℤ→Bool) (u z:ℤ) (hz:0<z) (h:labTwoSided ζ) (h0:ζ 0=true) (hu:ζ u=true) (hv:ζ (u+z)=false):
    0≤orderArrowShift ζ u z:=by
  let d:=orderArrowShift ζ u z
  have H:=(orderArrowShift_spec ζ u z h h0 hu hv).2.1
  change orderedIntervalCount ζ 0 d-jumpCurrent d u (u+z)=0 at H
  by_contra! hn
  have hn':d<0:=hn
  rw [intervalCount_left ζ 0 d hn'] at H
  have hs:(1:ℤ)≤∑r∈Finset.Ioc d 0,occupationInt ζ r:=by
    have q:=Finset.single_le_sum (f:=occupationInt ζ) (fun r hr=>occupationInt_nonneg ζ r) (show (0:ℤ)∈Finset.Ioc d 0 by simp [hn'])
    simpa [occupationInt,h0] using q
  have hJ:0≤jumpCurrent d u (u+z):=by rw [jumpCurrent_crossing_sign];split_ifs <;> omega
  omega
theorem orderArrowShift_nonpos (ζ:ℤ→Bool) (u z:ℤ) (hz:z<0) (h:labTwoSided ζ) (h0:ζ 0=true) (hu:ζ u=true) (hv:ζ (u+z)=false):
    orderArrowShift ζ u z≤0:=by
  let d:=orderArrowShift ζ u z
  obtain ⟨hd,hD,_⟩:=orderArrowShift_spec ζ u z h h0 hu hv
  change ordinaryJump ζ u (u+z) d=true at hd
  change orderedIntervalCount ζ 0 d-jumpCurrent d u (u+z)=0 at hD
  by_contra! hn
  have hn':0<d:=hn
  rw [intervalCount_right ζ 0 d hn'] at hD
  have hJ:jumpCurrent d u (u+z)≤0:=by rw [jumpCurrent_crossing_sign];split_ifs <;> omega
  have hs:0≤∑r∈Finset.Ioc 0 d,occupationInt ζ r:=Finset.sum_nonneg fun r hr=>occupationInt_nonneg ζ r
  by_cases hdest:d=u+z
  · have hJ':jumpCurrent d u (u+z)= -1:=by rw [jumpCurrent_crossing_sign,if_neg (by omega),if_pos (by omega)]
    omega
  · have hd0:ζ d=true:=by unfold ordinaryJump at hd;rw [if_neg hdest] at hd;split_ifs at hd <;> simp_all
    have H:=Finset.single_le_sum (f:=occupationInt ζ) (fun r hr=>occupationInt_nonneg ζ r) (show d∈Finset.Ioc 0 d by simp [hn'])
    have h1:(1:ℤ)≤∑r∈Finset.Ioc 0 d,occupationInt ζ r:=by simpa [occupationInt,hd0] using H
    omega
#print axioms occupationInt_nonneg
#print axioms orderArrowShift_nonneg
#print axioms orderArrowShift_nonpos
end
end ASEP1D
