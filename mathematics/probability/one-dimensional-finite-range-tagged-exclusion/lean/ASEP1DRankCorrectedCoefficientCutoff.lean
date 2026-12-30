import ASEP1DRankCorrectedLineCylinder
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem rankCorrectedLineCoefficient_cutoff (S:Finset ℤ) (p:ℤ→ℝ) (R T L:ℤ) (hR:0≤R) (hRT:R≤T)
    (hZ:∀z∈S,|z|≤L) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F) (η:ℤ→Bool):
    rankCorrectedLineCoefficient S p R L F η=rankCorrectedLineCoefficient S p T L F η:=by
  unfold rankCorrectedLineCoefficient
  apply Finset.sum_congr rfl;intro z hz
  congr 1
  apply Finset.sum_subset
  · intro u hu;rw [Finset.mem_Icc] at hu ⊢;omega
  · intro u hu hn
    have H:R+L< |u|:=by rw [Finset.mem_Icc,←abs_le] at hn;omega
    have he:=rankCorrectedLocal_far F R hR hF u z (by linarith [hZ z hz])
    rw [he];norm_num
theorem rankCorrectedLineCoefficient_nonneg (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (R L:ℤ) (F:(ℤ→Bool)→ℝ) (η:ℤ→Bool):
    0≤rankCorrectedLineCoefficient S p R L F η:=by
  unfold rankCorrectedLineCoefficient
  exact Finset.sum_nonneg fun z _=>mul_nonneg (hp z) (Finset.sum_nonneg fun _ _=>sq_nonneg _)
theorem rankCorrectedLocal_difference (F G:LineCylinderSpace) (u z:ℤ) (η:ℤ→Bool):
    rankCorrectedLocal F.1 u z η-rankCorrectedLocal G.1 u z η=(F-G).1 (markedArrowUpdate u z η)-(F-G).1 η:=by
  unfold rankCorrectedLocal
  simp only [Submodule.coe_sub,Pi.sub_apply]
  ring
#print axioms rankCorrectedLineCoefficient_cutoff
#print axioms rankCorrectedLineCoefficient_nonneg
#print axioms rankCorrectedLocal_difference
end
end ASEP1D
