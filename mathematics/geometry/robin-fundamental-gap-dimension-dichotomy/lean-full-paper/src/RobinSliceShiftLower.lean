import RobinSliceGroundProjection
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology Interval ContDiff
namespace RobinFull
open RobinInterval
set_option maxHeartbeats 800000
def sliceHalfWidth (l r : ℝ) := (r-l)/2
def sliceCenter (l r : ℝ) := (l+r)/2
def sliceShiftMode (l r β : ℝ) (t : ℝ) :=
  sliceCosMode (sliceHalfWidth l r) β (t-sliceCenter l r)
def sliceGroundEnergy (l r β : ℝ) := (evenRoot (sliceHalfWidth l r*β)/sliceHalfWidth l r)^2
def sliceGapEnergy (l r β : ℝ) := (oddRoot (sliceHalfWidth l r*β)/sliceHalfWidth l r)^2-sliceGroundEnergy l r β
theorem slice_shift_mode_smooth (l r β : ℝ) : ContDiff ℝ ∞ (sliceShiftMode l r β) :=
  (slice_cos_mode_smooth _ _).comp (contDiff_id.sub contDiff_const)
theorem slice_mass_shift {l r : ℝ} (f : ℝ→ℝ) :
    sliceMass (-sliceHalfWidth l r) (sliceHalfWidth l r) (fun t=>f (t+sliceCenter l r))=sliceMass l r f := by
  unfold sliceMass
  rw [intervalIntegral.integral_comp_add_right (fun t=>f t ^ 2) (sliceCenter l r)]
  congr 2 <;> unfold sliceHalfWidth sliceCenter <;> ring
theorem slice_inner_shift {l r : ℝ} (f g : ℝ→ℝ) :
    sliceInner (-sliceHalfWidth l r) (sliceHalfWidth l r) (fun t=>f (t+sliceCenter l r))
      (fun t=>g (t+sliceCenter l r))=sliceInner l r f g := by
  unfold sliceInner
  rw [intervalIntegral.integral_comp_add_right (fun t=>f t*g t) (sliceCenter l r)]
  congr 2 <;> unfold sliceHalfWidth sliceCenter <;> ring
theorem slice_form_shift {l r β : ℝ} {f : ℝ→ℝ} (hf : ContDiff ℝ 1 f) :
    sliceRobinForm (-sliceHalfWidth l r) (sliceHalfWidth l r) β (fun t=>f (t+sliceCenter l r))=sliceRobinForm l r β f := by
  have hD (t : ℝ) : deriv (fun s=>f (s+sliceCenter l r)) t=deriv f (t+sliceCenter l r) :=
    (by simpa using ((hf.differentiable (by norm_num) _).hasDerivAt.comp t ((hasDerivAt_id t).add_const (sliceCenter l r))).deriv)
  unfold sliceRobinForm
  simp_rw [hD]
  rw [intervalIntegral.integral_comp_add_right (fun t=>deriv f t ^ 2) (sliceCenter l r)]
  have h1 : -sliceHalfWidth l r+sliceCenter l r=l := by unfold sliceHalfWidth sliceCenter;ring
  have h2 : sliceHalfWidth l r+sliceCenter l r=r := by unfold sliceHalfWidth sliceCenter;ring
  rw [h1,h2]
theorem slice_shift_mode_mass_pos {l r β : ℝ} (hlr : l<r) :
    0<sliceMass l r (sliceShiftMode l r β) := by
  unfold sliceMass
  apply intervalIntegral.integral_pos hlr ((slice_shift_mode_smooth l r β).continuous.pow 2).continuousOn
    (fun _ _=>sq_nonneg _)
  refine ⟨sliceCenter l r,⟨?_,?_⟩,?_⟩
  · unfold sliceCenter; linarith
  · unfold sliceCenter; linarith
  · simp [sliceShiftMode,sliceCosMode]
def sliceShiftCoeff (l r β : ℝ) (f : ℝ→ℝ) : ℝ :=
  sliceInner l r f (sliceShiftMode l r β)/sliceMass l r (sliceShiftMode l r β)
theorem slice_shift_lower {l r β : ℝ} (hlr : l<r) (hβ : 0≤β) (f : ℝ→ℝ) (hf : ContDiff ℝ 1 f) :
    sliceGroundEnergy l r β*sliceMass l r f+
      sliceGapEnergy l r β*sliceMass l r (fun t=>f t-sliceShiftCoeff l r β f*sliceShiftMode l r β t)≤sliceRobinForm l r β f := by
  let a:=sliceHalfWidth l r
  let c:=sliceCenter l r
  let g:=sliceShiftMode l r β
  let b:=sliceShiftCoeff l r β f
  have ha : 0<a := by dsimp [a,sliceHalfWidth]; linarith
  have hg : ContDiff ℝ 1 g:=(slice_shift_mode_smooth _ _ _).of_le (by norm_num)
  have hMass:=slice_shift_mode_mass_pos (β:=β) hlr
  have hO : sliceInner l r (fun t=>f t-b*g t) g=0 := by
    rw [slice_inner_sub_smul l r b hf.continuous hg.continuous]
    dsimp [b,sliceShiftCoeff,g]
    field_simp [hMass.ne']
    ring
  have he (t : ℝ) : g (t+c)=sliceCosMode a β t := by
    dsimp [g,sliceShiftMode,c,a]; rw [add_sub_cancel_right]
  have hShift : ContDiff ℝ 1 (fun t=>f (t+c)):=hf.comp (contDiff_id.add contDiff_const)
  have H:=slice_inner_shift (l:=l) (r:=r) (fun t=>f t-b*g t) g
  change sliceInner (-a) a (fun t=>f (t+c)-b*g (t+c)) (fun t=>g (t+c))=_ at H
  simp_rw [he] at H
  rw [hO] at H
  have L:=slice_ground_remainder_lower ha hβ (fun t=>f (t+c)) hShift b H
  change sliceGroundEnergy l r β*sliceMass (-a) a (fun t=>f (t+c))+
    sliceGapEnergy l r β*sliceMass (-a) a (fun t=>f (t+c)-b*sliceCosMode a β t)≤sliceRobinForm (-a) a β (fun t=>f (t+c)) at L
  have hR:=slice_mass_shift (l:=l) (r:=r) (fun t=>f t-b*g t)
  change sliceMass (-a) a (fun t=>f (t+c)-b*g (t+c))=_ at hR
  simp_rw [he] at hR
  rw [slice_mass_shift,hR,slice_form_shift hf] at L
  exact L
#print axioms slice_shift_mode_smooth
#print axioms slice_mass_shift
#print axioms slice_inner_shift
#print axioms slice_form_shift
#print axioms slice_shift_mode_mass_pos
#print axioms slice_shift_lower
end RobinFull
