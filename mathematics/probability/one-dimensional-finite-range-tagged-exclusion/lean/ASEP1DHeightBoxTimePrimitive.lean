import ASEP1DHeightBoxSlope
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
theorem heightBounded_intervalIntegrable (f:ℝ→ℝ) (hf:Measurable f) (B:ℝ) (hB:∀x,|f x|≤B) (a b:ℝ):
    IntervalIntegrable f volume a b:=by
  constructor <;> exact (integrableOn_const (μ:=volume) (s:=Ioc _ _) (C:=B) (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)).mono' hf.aestronglyMeasurable (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs];exact hB x)
theorem heightClipFloorSlope_bound (x:ℝ):|heightClipFloorSlope x|≤1:=by
  unfold heightClipFloorSlope
  split_ifs <;> norm_num
theorem heightBoxTimeSlope_measurable (N:ℕ) (y c:ℝ) (k:ℤ):
    Measurable (fun t:ℝ=>heightBoxTimeSlope N (y+c*t) c k):=by
  unfold heightBoxTimeSlope
  exact (measurable_const.mul ((heightClipFloorSlope_measurable.comp (by fun_prop)).sub
    (heightClipFloorSlope_measurable.comp (by fun_prop)))).div_const _
theorem heightBoxTimeSlope_bound (N:ℕ) (y c:ℝ) (k:ℤ):
    |heightBoxTimeSlope N y c k|≤2*|c|/N:=by
  unfold heightBoxTimeSlope
  rw [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h:|heightClipFloorSlope (y+N-k)-heightClipFloorSlope (y-k)|≤2:=
    (abs_sub _ _).trans (by linarith [heightClipFloorSlope_bound (y+N-k),heightClipFloorSlope_bound (y-k)])
  nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg c)]
theorem heightBoxTimeSlope_integral (N:ℕ) (y c:ℝ) (k:ℤ) (a b:ℝ):
    (∫t in a..b,heightBoxTimeSlope N (y+c*t) c k)=heightBoxWeight N (y+c*b) k-heightBoxWeight N (y+c*a) k:=by
  have F(d:ℝ):IntervalIntegrable (fun t:ℝ=>c*heightClipFloorSlope (d+c*t)) volume a b:=by
    apply heightBounded_intervalIntegrable _ (by exact measurable_const.mul (heightClipFloorSlope_measurable.comp (by fun_prop))) |c|
    intro x
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (heightClipFloorSlope_bound _)
  have he:(fun t:ℝ=>heightBoxTimeSlope N (y+c*t) c k)=(fun t:ℝ=>
    (c*heightClipFloorSlope (y+N-k+c*t)-c*heightClipFloorSlope (y-k+c*t))/N):=by
    funext t
    unfold heightBoxTimeSlope
    rw [show y+c*t+↑N-(k:ℝ)=y+↑N-k+c*t by ring,show y+c*t-(k:ℝ)=y-k+c*t by ring]
    ring
  rw [he,intervalIntegral.integral_div,intervalIntegral.integral_sub (F (y+N-k)) (F (y-k)),
    heightClipFloorSlope_affineIntegral,heightClipFloorSlope_affineIntegral]
  unfold heightBoxWeight
  rw [show y+c*b+↑N-(k:ℝ)=y+↑N-k+c*b by ring,show y+c*a+↑N-(k:ℝ)=y+↑N-k+c*a by ring,
    show y+c*b-(k:ℝ)=y-k+c*b by ring,show y+c*a-(k:ℝ)=y-k+c*a by ring]
  ring
#print axioms heightBounded_intervalIntegrable
#print axioms heightBoxTimeSlope_measurable
#print axioms heightBoxTimeSlope_integral
end
end ASEP1D
