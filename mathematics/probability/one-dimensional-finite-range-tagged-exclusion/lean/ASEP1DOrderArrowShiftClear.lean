import ASEP1DOrderArrowShiftSign
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem orderArrowShift_clearRight (ζ:ℤ→Bool) (z:ℤ) (hz:0<z) (h:labTwoSided ζ) (h0:ζ 0=true)
    (hclear:∀x,0<x→x≤z→ζ x=false):orderArrowShift ζ 0 z=z:=by
  have hv:=hclear z hz le_rfl
  symm
  apply (orderArrowShift_spec ζ 0 z h h0 h0 (by simpa using hv)).2.2 z
  · simpa using ordinaryJump_destination ζ 0 z
  · rw [intervalCount_right ζ 0 z hz,jumpCurrent_crossing_sign]
    norm_num
    have H:∑r∈Finset.Ioc 0 z,occupationInt ζ r=0:=by
      apply Finset.sum_eq_zero
      intro x hx
      have hx':=Finset.mem_Ioc.mp hx
      simp [occupationInt,hclear x hx'.1 hx'.2]
    rw [H]
    split_ifs <;> omega
theorem orderArrowShift_clearLeft (ζ:ℤ→Bool) (z:ℤ) (hz:z<0) (h:labTwoSided ζ) (h0:ζ 0=true)
    (hclear:∀x,z≤x→x<0→ζ x=false):orderArrowShift ζ 0 z=z:=by
  have hv:=hclear z le_rfl hz
  symm
  apply (orderArrowShift_spec ζ 0 z h h0 h0 (by simpa using hv)).2.2 z
  · simpa using ordinaryJump_destination ζ 0 z
  · rw [intervalCount_left ζ 0 z hz,jumpCurrent_crossing_sign]
    have H:∑r∈Finset.Ioc z 0,occupationInt ζ r=1:=by
      rw [Finset.Ioc_eq_cons_Ioo hz,Finset.sum_cons]
      have he:∑r∈Finset.Ioo z 0,occupationInt ζ r=0:=by
        apply Finset.sum_eq_zero
        intro x hx
        have hx':=Finset.mem_Ioo.mp hx
        simp [occupationInt,hclear x hx'.1.le hx'.2]
      simp [occupationInt,h0]
      intro x hx1 hx2
      exact hclear x hx1.le hx2
    rw [H]
    split_ifs <;> omega
#print axioms orderArrowShift_clearRight
#print axioms orderArrowShift_clearLeft
end
end ASEP1D
