import ChasmanBallGridPairBound

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1000000

/-- Identification of the actual squared L² metric with the physical
Lebesgue mass. This includes actual almost-everywhere representatives. -/
lemma plate_memLp_norm_sq {X:Type*}[MeasurableSpace X]{μ:Measure X}
    {F:X→ℝ}(hF:MemLp F 2 μ):
    ‖hF.toLp F‖^2=∫x,F x^2 ∂μ:=by
  rw [Lp.norm_toLp,MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hF]
  have h:(∫x,‖F x‖ ^ (2:ℝ) ∂μ)=(∫x,F x^2 ∂μ):=by
    apply integral_congr_ae
    exact Eventually.of_forall (fun x=>by change ‖F x‖ ^ (2:ℝ)=F x^2; rw [Real.rpow_two,Real.norm_eq_abs,sq_abs])
  simp only [ENNReal.toReal_ofNat] -- real exponent 2
  rw [h]
  have H:0≤∫x,F x^2 ∂μ:=integral_nonneg (fun _=>sq_nonneg _)
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg H _)]
  rw [show (2:ℝ)⁻¹=1/2 by norm_num,←Real.sqrt_eq_rpow]
  exact Real.sq_sqrt H

lemma plate_memLp_dist_sq {X:Type*}[MeasurableSpace X]{μ:Measure X}
    {F f:X→ℝ}(hF:MemLp F 2 μ)(hf:MemLp f 2 μ):
    dist (hF.toLp F) (hf.toLp f)^2=∫x,(F x-f x)^2 ∂μ:=by
  rw [dist_eq_norm]
  have E:hF.toLp F-hf.toLp f=(hF.sub hf).toLp (F-f):=by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (hF.toLp F) (hf.toLp f),hF.coeFn_toLp,hf.coeFn_toLp,(hF.sub hf).coeFn_toLp] with x ha hb hc hd
    simpa only [Pi.sub_apply,ha,hb,hc,hd]
  rw [E,plate_memLp_norm_sq]
  rfl

#print axioms plate_memLp_norm_sq
#print axioms plate_memLp_dist_sq
end
end ChasmanFreePlate
