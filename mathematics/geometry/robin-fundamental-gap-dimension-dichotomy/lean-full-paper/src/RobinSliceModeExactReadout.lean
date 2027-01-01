import RobinSliceShiftLower
import RobinMovingRootRegularity
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology Interval
namespace RobinFull
open RobinInterval
set_option maxHeartbeats 1200000
theorem slice_shift_mode_form_exact {l r β : ℝ} (hlr:l<r) (hβ:0≤β) :
    sliceRobinForm l r β (sliceShiftMode l r β)=sliceGroundEnergy l r β*sliceMass l r (sliceShiftMode l r β) := by
  let a:=sliceHalfWidth l r
  let c:=sliceCenter l r
  let f:=sliceShiftMode l r β
  have ha:0<a:=by dsimp [a,sliceHalfWidth];linarith
  have hf : ContDiff ℝ 1 f:=(slice_shift_mode_smooth l r β).of_le (by norm_num)
  have he:(fun t=>f (t+c))=sliceCosMode a β:=by funext t;dsimp [f,sliceShiftMode,c,a];rw [add_sub_cancel_right]
  have hM:=slice_mass_shift (l:=l) (r:=r) f
  have hQ:=slice_form_shift (l:=l) (r:=r) (β:=β) hf
  change sliceMass (-a) a (fun t=>f (t+c))=sliceMass l r f at hM
  change sliceRobinForm (-a) a β (fun t=>f (t+c))=sliceRobinForm l r β f at hQ
  rw [he] at hM hQ
  rw [←hQ,←hM,slice_cos_form_eq a β ha hβ]
  rfl
theorem slice_scaled_mode_form_exact {l r β : ℝ} (hlr:l<r) (hβ:0≤β) (g:ℝ) :
    sliceRobinForm l r β (fun y=>g*sliceShiftMode l r β y)=
      sliceGroundEnergy l r β*sliceMass l r (fun y=>g*sliceShiftMode l r β y) := by
  have hg:ContDiff ℝ 1 (sliceShiftMode l r β):=(slice_shift_mode_smooth _ _ _).of_le (by norm_num)
  have hD (y:ℝ):deriv (fun t=>g*sliceShiftMode l r β t) y=g*deriv (sliceShiftMode l r β) y:=by
    exact (((hg.differentiable (by norm_num) y).hasDerivAt).const_mul g).deriv
  have H:=slice_shift_mode_form_exact hlr hβ
  unfold sliceRobinForm sliceMass at H ⊢
  simp_rw [hD,mul_pow,intervalIntegral.integral_const_mul]
  linarith only [congrArg (fun z=>g^2*z) H]
theorem slice_mode_mass_bounds {l r β : ℝ} (hlr:l<r) (hβ:0<β) :
    (r-l)/4≤sliceMass l r (sliceShiftMode l r β) ∧ sliceMass l r (sliceShiftMode l r β)≤r-l := by
  let a:=sliceHalfWidth l r
  let q:=evenRoot (a*β)
  have ha:0<a:=by dsimp [a,sliceHalfWidth];linarith
  have hq: q∈Icc 0 (π/2):=⟨(evenRoot_pos_spec (mul_pos ha hβ)).1.1.le,(evenRoot_pos_spec (mul_pos ha hβ)).1.2.le⟩
  let f:=sliceShiftMode l r β
  have hShift:=slice_mass_shift (l:=l) (r:=r) f
  have he:(fun t=>f (t+sliceCenter l r))=sliceCosMode a β:=by funext t;dsimp [f,sliceShiftMode,a];rw [add_sub_cancel_right]
  rw [he] at hShift
  rw [←hShift]
  have hScale : sliceMass (-a) a (sliceCosMode a β)=2*a*unitCosMass q := by
    unfold sliceMass unitCosMass unitCosRaw sliceCosMode
    have hM:=intervalIntegral.integral_comp_mul_right (f:=fun t=>cos (2*q*t)^2) (a:=(-a)) (b:=a) (c:=(2*a)⁻¹) (inv_ne_zero (mul_ne_zero (by norm_num) ha.ne'))
    have hEq (t:ℝ):cos (2*q*(t*(2*a)⁻¹))^2=cos (evenRoot (a*β)/a*t)^2:=by
      congr 2;dsimp [q];field_simp [ha.ne']
    simp_rw [hEq] at hM
    have hA : -a*(2*a)⁻¹= -1/2:=by field_simp [ha.ne']
    have hB : a*(2*a)⁻¹=1/2:=by field_simp [ha.ne']
    rw [hA,hB] at hM
    simpa [inv_inv,mul_comm] using hM
  change (r-l)/4≤sliceMass (-a) a (sliceCosMode a β) ∧ sliceMass (-a) a (sliceCosMode a β)≤r-l
  rw [hScale]
  have hLow:=unit_cos_mass_lower hq
  have hUp : unitCosMass q≤1 := by
    unfold unitCosMass
    have H : (∫ t in (-1/2:ℝ)..(1/2),unitCosRaw q t^2)≤∫ t in (-1/2:ℝ)..(1/2),(1:ℝ) := intervalIntegral.integral_mono_on (by norm_num : (-1/2:ℝ)≤1/2)
      ((show Continuous (fun t=>unitCosRaw q t^2) by unfold unitCosRaw;fun_prop).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun t _=>by
        unfold unitCosRaw
        have H:=pow_le_pow_left₀ (abs_nonneg (cos (2*q*t))) (abs_cos_le_one _) 2
        rw [sq_abs,one_pow] at H
        exact H)
    norm_num at H
    simpa only [neg_div] using H
  change (r-l)/4≤2*a*unitCosMass q ∧ 2*a*unitCosMass q≤r-l
  have hE:2*a=r-l:=by dsimp [a,sliceHalfWidth];ring
  rw [hE]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hLow (sub_nonneg.mpr hlr.le),mul_le_mul_of_nonneg_left hUp (sub_nonneg.mpr hlr.le)]
#print axioms slice_shift_mode_form_exact
#print axioms slice_scaled_mode_form_exact
#print axioms slice_mode_mass_bounds
end RobinFull
