import ASEP1DRankCorrectedCoefficientCutoff
import ASEPActualPalmMarkedCorrectedDensityYoung
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem rankCorrectedLineCoefficient_young (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (R L:ℤ) (F G:LineCylinderSpace)
    (e:ℝ) (he:0<e) (η:ℤ→Bool):
    |rankCorrectedLineCoefficient S p R L F.1 η-rankCorrectedLineCoefficient S p R L G.1 η|≤
      e*(rankCorrectedLineCoefficient S p R L F.1 η+rankCorrectedLineCoefficient S p R L G.1 η)+e⁻¹*lineArrowSquare true S p R L (F-G).1 η:=by
  unfold rankCorrectedLineCoefficient lineArrowSquare
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑z∈S,p z*∑u∈Finset.Icc (-(R+L)) (R+L),(e*((rankCorrectedLocal F.1 u z η)^2+(rankCorrectedLocal G.1 u z η)^2)+e⁻¹*((F-G).1 (markedArrowUpdate u z η)-(F-G).1 η)^2):=by
      apply Finset.sum_le_sum
      intro z hz
      rw [←mul_sub,abs_mul,abs_of_nonneg (hp z),←Finset.sum_sub_distrib]
      apply mul_le_mul_of_nonneg_left _ (hp z)
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro u hu
      have H:=actualPalmMarkedRealSquareYoung (rankCorrectedLocal F.1 u z η) (rankCorrectedLocal G.1 u z η) e he
      rwa [rankCorrectedLocal_difference F G u z η] at H
    _=_:=by
      simp only [if_true,mul_add,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro z hz
      apply Finset.sum_congr rfl;intro u hu
      ring
#print axioms rankCorrectedLineCoefficient_young
end
end ASEP1D
