import ScottPhysicalCellL1Change

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Metric Filter
open scoped ENNReal Topology
local notation "X" => Space 3
set_option maxHeartbeats 700000

def tagFourVolume:ℝ:=(volume (ball (0:X) 4)).toReal

theorem tag_four_volume_pos :0<tagFourVolume:=
  ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne

theorem physical_cell_volume {a:ℝ}(ha:0<a)(p:X):
    (volume (ball p (4*a))).toReal=a^3*tagFourVolume:=by
  have h:=physical_cell_integral_change ha p 4 (fun _=> (1:ℝ)) measurable_const
  simp only [mul_one,integral_const,smul_eq_mul,measureReal_def,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,one_mul] at h
  rw [mul_comm 4 a,←h,mul_comm]
  rfl

theorem inner_physical_cell_volume {Z:ℝ}(hz:0<Z)(p:X):
    (volume (ball p (4/Z))).toReal=tagFourVolume*Z^(-(3:ℝ)):=by
  rw [show 4/Z=4*(1/Z) by ring,physical_cell_volume (one_div_pos.mpr hz),
    Real.rpow_neg hz.le,Real.rpow_ofNat,one_div_pow,one_div,mul_comm]

end
end ScottKinetic
#print axioms ScottKinetic.physical_cell_volume
#print axioms ScottKinetic.inner_physical_cell_volume
