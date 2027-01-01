import RobinSliceCosWeak
import RobinSliceOddNodal
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology Interval ContDiff
namespace RobinFull
open RobinInterval
set_option maxHeartbeats 1000000
theorem slice_cos_form_eq (a β : ℝ) (ha : 0<a) (hβ : 0≤β) :
    sliceRobinForm (-a) a β (sliceCosMode a β)=
      (evenRoot (a*β)/a)^2*sliceMass (-a) a (sliceCosMode a β) := by
  have H:=slice_cos_mode_weak ha hβ (sliceCosMode a β) ((slice_cos_mode_smooth a β).of_le (by norm_num))
  unfold sliceBilinear sliceInner at H
  unfold sliceRobinForm sliceMass
  simpa [pow_two] using H
theorem slice_even_odd_frequency_order {a β : ℝ} (ha : 0<a) (hβ : 0≤β) :
    (evenRoot (a*β)/a)^2 < (oddRoot (a*β)/a)^2 := by
  rw [div_pow,div_pow]
  exact div_lt_div_of_pos_right (root_sq_order (mul_nonneg ha.le hβ)) (sq_pos_of_pos ha)
theorem slice_orthogonal_odd_lower {a β : ℝ} (ha : 0<a) (hβ : 0≤β)
    (f : ℝ→ℝ) (hf : ContDiff ℝ 1 f) (hO : sliceInner (-a) a f (sliceCosMode a β)=0) :
    (oddRoot (a*β)/a)^2*sliceMass (-a) a f≤sliceRobinForm (-a) a β f := by
  let g:=sliceCosMode a β
  have hg : ContDiff ℝ 1 g:=(slice_cos_mode_smooth a β).of_le (by norm_num)
  let h:=fun x=>f x-f 0*g x
  have hh : ContDiff ℝ 1 h:=hf.sub (hg.const_smul (f 0))
  have h0 : h 0=0:=by simp [h,g,sliceCosMode]
  have hL:=slice_odd_nodal_lower ha hβ h hh h0
  have hCross := slice_cos_mode_weak ha hβ f hf
  change sliceInner (-a) a f g=0 at hO
  change sliceBilinear (-a) a β f g=_ at hCross
  rw [hO,mul_zero] at hCross
  have hMass:=slice_mass_sub_smul (-a) a (f 0) hf.continuous hg.continuous
  have hQ:=slice_form_sub_smul (-a) a β (f 0) hf hg
  change (oddRoot (a*β)/a)^2*sliceMass (-a) a (fun x=>f x-f 0*g x)≤sliceRobinForm (-a) a β (fun x=>f x-f 0*g x) at hL
  rw [hMass,hQ,hO,hCross,slice_cos_form_eq a β ha hβ] at hL
  have hDiff:=mul_nonneg (sub_nonneg.mpr (slice_even_odd_frequency_order ha hβ).le)
    (mul_nonneg (sq_nonneg (f 0)) (slice_mass_nonneg (by linarith : -a≤a) g))
  nlinarith only [hL,hDiff]
theorem slice_ground_remainder_lower {a β : ℝ} (ha : 0<a) (hβ : 0≤β)
    (f : ℝ→ℝ) (hf : ContDiff ℝ 1 f) (c : ℝ)
    (hO : sliceInner (-a) a (fun x=>f x-c*sliceCosMode a β x) (sliceCosMode a β)=0) :
    (evenRoot (a*β)/a)^2*sliceMass (-a) a f+
      ((oddRoot (a*β)/a)^2-(evenRoot (a*β)/a)^2)*
        sliceMass (-a) a (fun x=>f x-c*sliceCosMode a β x)≤sliceRobinForm (-a) a β f := by
  let g:=sliceCosMode a β
  have hg : ContDiff ℝ 1 g:=(slice_cos_mode_smooth a β).of_le (by norm_num)
  let w:=fun x=>f x-c*g x
  have hw : ContDiff ℝ 1 w:=hf.sub (hg.const_smul c)
  have hL:=slice_orthogonal_odd_lower ha hβ w hw hO
  have hC := slice_inner_sub_smul (-a) a c hf.continuous hg.continuous
  rw [hO] at hC
  have hX : sliceInner (-a) a f g=c*sliceMass (-a) a g:=by linarith
  have hCross:=slice_cos_mode_weak ha hβ f hf
  change sliceBilinear (-a) a β f g=_ at hCross
  rw [hX] at hCross
  have hM:=slice_mass_sub_smul (-a) a c hf.continuous hg.continuous
  have hQ:=slice_form_sub_smul (-a) a β c hf hg
  change sliceMass (-a) a w=_ at hM
  change sliceRobinForm (-a) a β w=_ at hQ
  rw [hX] at hM
  rw [hCross,slice_cos_form_eq a β ha hβ] at hQ
  change (evenRoot (a*β)/a)^2*sliceMass (-a) a f+
    ((oddRoot (a*β)/a)^2-(evenRoot (a*β)/a)^2)*sliceMass (-a) a w≤_
  nlinarith only [hL,hM,hQ]
#print axioms slice_cos_form_eq
#print axioms slice_even_odd_frequency_order
#print axioms slice_orthogonal_odd_lower
#print axioms slice_ground_remainder_lower
end RobinFull
