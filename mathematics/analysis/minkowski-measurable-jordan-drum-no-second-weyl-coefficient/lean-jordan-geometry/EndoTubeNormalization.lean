import EndoRoomPairTube
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
noncomputable section
namespace EndoJordan
open Set Filter MeasureTheory EndoSpray
open scoped Topology BigOperators

def flattenedRoomTubeSum (D : ℝ) (q : ℕ) (ε : ℝ) : ℝ :=
  ∑' j, (paperScale D (2*q) j)^2 * pairTube (ε/paperScale D (2*q) j)

theorem positive_paperScale (D : ℝ) (q j : ℕ) : 0 < paperScale D (2*q) j := by
  unfold paperScale
  apply Real.rpow_pos_of_pos
  exact_mod_cast Nat.zero_lt_of_lt (lt_of_lt_of_le (Nat.zero_lt_succ j) (blockTop_ge (2*q) j))

theorem tubeProfile_scale {D J r : ℝ} (hJ : 0<J) (hr : 0<r) :
    tubeProfile (J^(2/D)*r^2) =
      J^(2/D)*(r^2*pairTube (J^(-1/D)/r)) := by
  have H : J^(2/D)*r^2 = (J^(1/D)*r)^2 := by
    rw [mul_pow, ← Real.rpow_two (J^(1/D)), ← Real.rpow_mul hJ.le]
    congr 2
    ring
  have hp : 0 < J^(1/D)*r := mul_pos (Real.rpow_pos_of_pos hJ _) hr
  unfold tubeProfile
  rw [if_pos (by rw [H]; positivity), show Real.sqrt (J^(2/D)*r^2) = J^(1/D)*r by
    rw [H,Real.sqrt_sq hp.le]]
  have K : 1/(J^(1/D)*r) = J^(-1/D)/r := by
    rw [show -1/D=-(1/D) by ring, Real.rpow_neg hJ.le]
    field_simp [ne_of_gt hr,ne_of_gt (Real.rpow_pos_of_pos hJ (1/D:ℝ))]
  rw [K,mul_assoc]

theorem weightedTubeCount_normalization {D J : ℝ} (hD : 0<D) (hJ : 0<J) (q : ℕ) :
    weightedTubeCount D q J =
      (J^(-1/D))^(D-2) * flattenedRoomTubeSum D q (J^(-1/D)) := by
  unfold weightedTubeCount flattenedRoomTubeSum
  simp_rw [tubeProfile_scale hJ (positive_paperScale D q _)]
  rw [tsum_mul_left]
  have he : (-1/D)*(D-2) = 2/D-1 := by field_simp; ring
  rw [← Real.rpow_mul hJ.le,he,Real.rpow_sub hJ]
  rw [Real.rpow_one]
  ring

theorem printed_flattened_room_tube_limit {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ) :
    Tendsto (fun ε : ℝ => ε^(D-2) * flattenedRoomTubeSum D q ε) (𝓝[>] 0)
      (𝓝 (tubeLimitConstant D)) := by
  have hp : 0<D := by linarith
  have hf : Tendsto (fun ε : ℝ => ε^(-D)) (𝓝[>] 0) atTop := by
    apply ((tendsto_rpow_atTop hp).comp tendsto_inv_nhdsGT_zero).congr'
    filter_upwards [self_mem_nhdsWithin] with ε (he : 0<ε)
    simp [Real.inv_rpow he.le, Real.rpow_neg he.le]
  refine ((weightedTubeCount_limit hD hD₂ q).comp hf).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0<ε)
  have H : (ε^(-D))^(-1/D) = ε := by
    rw [← Real.rpow_mul he.le, show (-D)*(-1/D)=1 by field_simp, Real.rpow_one]
  change weightedTubeCount D q (ε^(-D)) = _
  rw [weightedTubeCount_normalization hp (Real.rpow_pos_of_pos he _) q,H]

#print axioms printed_flattened_room_tube_limit
#print axioms weightedTubeCount_normalization
end EndoJordan
