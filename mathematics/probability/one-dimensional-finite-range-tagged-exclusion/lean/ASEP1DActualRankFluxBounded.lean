import ASEP1DActualRankFluxMeasurable
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def localRankJumpBound (u z:ℤ):ℝ:=((Finset.Ioo (min u (u+z)) (max u (u+z))).card:ℝ)+1
theorem localRankJumpBound_nonneg (u z:ℤ):0≤localRankJumpBound u z:=by unfold localRankJumpBound;positivity
theorem physicalRankJump_bound (η:ℤ→Bool) (u z j:ℤ):
    |(physicalLabelRank η u z j:ℝ)-(j:ℝ)|≤localRankJumpBound u z:=by
  unfold physicalLabelRank localRankJumpBound ordinaryRankIncrement
  push_cast
  rw [add_sub_cancel_left]
  split_ifs with hx hz
  · have H:=strictBetweenCount_bound (palmOccupation η) u (u+z)
    rw [abs_of_nonneg (by exact_mod_cast H.1)]
    have H2:(strictBetweenCount (palmOccupation η) u (u+z):ℝ)≤((Finset.Ioo (min u (u+z)) (max u (u+z))).card:ℝ):=by exact_mod_cast H.2
    linarith
  · have H:=strictBetweenCount_bound (palmOccupation η) u (u+z)
    rw [abs_neg,abs_of_nonneg (by exact_mod_cast H.1)]
    have H2:(strictBetweenCount (palmOccupation η) u (u+z):ℝ)≤((Finset.Ioo (min u (u+z)) (max u (u+z))).card:ℝ):=by exact_mod_cast H.2
    linarith
  · rw [jumpCurrent_crossing_sign]
    split_ifs <;> norm_num <;> positivity
theorem physicalRankCorrection_bound (η:ℤ→Bool) (u z j:ℤ) (F:(ℤ→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C):
    |physicalRankCorrection η u z F j|≤localRankJumpBound u z+2*C:=by
  unfold physicalRankCorrection
  rw [show ((physicalLabelRank η u z j:ℝ)+F (orderReroot (orderArrowUpdate η u z) (physicalLabelRank η u z j))-
    ((j:ℝ)+F (orderReroot (orderArrowUpdate η u z) j)))=((physicalLabelRank η u z j:ℝ)-(j:ℝ))+
    (F (orderReroot (orderArrowUpdate η u z) (physicalLabelRank η u z j))-F (orderReroot (orderArrowUpdate η u z) j)) by ring]
  apply (abs_add_le _ _).trans
  exact add_le_add (physicalRankJump_bound η u z j) ((abs_sub _ _).trans (by linarith [hC (orderReroot (orderArrowUpdate η u z) (physicalLabelRank η u z j)),hC (orderReroot (orderArrowUpdate η u z) j)]))
theorem gatedPhysicalRankFlux_bound (η:ℤ→Bool) (u z j:ℤ) (F:(ℤ→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C):
    |gatedPhysicalRankFlux η u z F j|≤((physicalRankBlock u z).card:ℝ)*(localRankJumpBound u z+2*C):=by
  have hC0:0≤C:=(abs_nonneg (F η)).trans (hC η)
  have hB:0≤localRankJumpBound u z+2*C:=by linarith [localRankJumpBound_nonneg u z]
  unfold gatedPhysicalRankFlux physicalRankFlux
  split_ifs with H
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _≤∑i∈physicalRankBlock u z,(localRankJumpBound u z+2*C):=by
        apply Finset.sum_le_sum
        intro i hi
        split_ifs
        · exact physicalRankCorrection_bound η u z i F C hC
        · simpa using hB
      _=_:=by simp;ring
  · rw [abs_zero];positivity
def actualRankFluxBound (S:Finset ℤ) (p:ℤ→ℝ) (C:ℝ):ℝ:=
  ∑z∈S,|p z| *∑u∈orderShiftRange z,((physicalRankBlock u z).card:ℝ)*(localRankJumpBound u z+2*C)
theorem actualRankFlux_bound (S:Finset ℤ) (p:ℤ→ℝ) (F:(ℤ→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C) (η:ℤ→Bool):
    |actualRankFlux S p F η|≤actualRankFluxBound S p C:=by
  unfold actualRankFlux actualRankFluxBound
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro z hz
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun u hu=>gatedPhysicalRankFlux_bound η u z 0 F C hC
#print axioms localRankJumpBound_nonneg
#print axioms physicalRankJump_bound
#print axioms physicalRankCorrection_bound
#print axioms gatedPhysicalRankFlux_bound
#print axioms actualRankFlux_bound
end
end ASEP1D
