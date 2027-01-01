import RobinSliceOddHalf
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology Interval
namespace RobinFull
open RobinInterval
set_option maxHeartbeats 850000
theorem slice_odd_nodal_lower {a β : ℝ} (ha : 0<a) (hβ : 0≤β)
    (f : ℝ→ℝ) (hf : ContDiff ℝ 1 f) (hf0 : f 0=0) :
    ((oddRoot (a*β)/a)^2)*sliceMass (-a) a f≤sliceRobinForm (-a) a β f := by
  let F:=fun x=>f (-x)
  have hF : ContDiff ℝ 1 F:=hf.comp (by fun_prop)
  have hF0 : F 0=0:=by simpa [F] using hf0
  have hD (x : ℝ) : deriv F x= -deriv f (-x) := by
    have H := ((hf.differentiable (by norm_num) (-x)).hasDerivAt.comp x (hasDerivAt_id x).neg)
    simpa [F] using H.deriv
  have hL:=slice_odd_half_lower ha hβ F hF hF0
  have hR:=slice_odd_half_lower ha hβ f hf hf0
  unfold sliceMass at hL hR
  change (oddRoot (a*β)/a)^2*(∫ x in 0..a,(f (-x))^2)≤(∫ x in 0..a,(deriv F x)^2)+β*(f (-a))^2 at hL
  simp_rw [hD,neg_sq] at hL
  rw [show (∫ x in 0..a,(f (-x))^2)=∫ x in -a..0,(f x)^2 by
    simpa using intervalIntegral.integral_comp_neg (f:=fun x=> (f x)^2) (a:=0) (b:=a),
    show (∫ x in 0..a,(deriv f (-x))^2)=∫ x in -a..0,(deriv f x)^2 by
    simpa using intervalIntegral.integral_comp_neg (f:=fun x=>(deriv f x)^2) (a:=0) (b:=a)] at hL
  unfold sliceRobinForm sliceMass
  rw [←intervalIntegral.integral_add_adjacent_intervals ((hf.continuous.pow 2).intervalIntegrable (-a) 0) ((hf.continuous.pow 2).intervalIntegrable 0 a),
    ←intervalIntegral.integral_add_adjacent_intervals (((hf.continuous_deriv (by norm_num)).pow 2).intervalIntegrable (-a) 0)
      (((hf.continuous_deriv (by norm_num)).pow 2).intervalIntegrable 0 a)]
  linarith
#print axioms slice_odd_nodal_lower
end RobinFull
