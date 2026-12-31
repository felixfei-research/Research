import BaurDiskSignedSectorLower
noncomputable section
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology
namespace BaurAnnulus
set_option maxHeartbeats 1800000

def baurPositiveCoeff (f:ℂ→ℂ) (m:ℤ) (r:ℝ) :=
  if 0<r then baurModeCoeff f m r else 0

theorem baur_mode_coeff_zero_of_circle_zero (f:ℂ→ℂ) (m:ℤ) (r:ℝ)
    (h:∀ θ,f (actualPolarPoint r θ)=0):
    baurModeCoeff f m r=0 := by
  unfold baurModeCoeff baurPolar baurCircleCoeff
  simp [h]

theorem baur_positive_coeff_left_zero (f:ℂ→ℂ) (m:ℤ) {l:ℝ}
    (hL:∀ z:ℂ,‖z‖≤l→f z=0) {r:ℝ} (hr:r≤l):
    baurPositiveCoeff f m r=0 := by
  unfold baurPositiveCoeff
  split_ifs with h
  · exact baur_mode_coeff_zero_of_circle_zero f m r (fun θ=>hL _ (by rw [actual_polar_point_norm r θ h.le];exact hr))
  · rfl

theorem baur_positive_coeff_right_zero (f:ℂ→ℂ) (m:ℤ) {u:ℝ} (hu:0<u)
    (hR:∀ z:ℂ,u≤‖z‖→f z=0) {r:ℝ} (hr:u≤r):
    baurPositiveCoeff f m r=0 := by
  rw [baurPositiveCoeff,if_pos (hu.trans_le hr)]
  exact baur_mode_coeff_zero_of_circle_zero f m r (fun θ=>hR _ (by rw [actual_polar_point_norm r θ (hu.trans_le hr).le];exact hr))

theorem baur_positive_coeff_smooth {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f) (m:ℤ) {l:ℝ}
    (hl:0<l) (hL:∀ z:ℂ,‖z‖≤l→f z=0):
    ContDiff ℝ 2 (baurPositiveCoeff f m) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases hr:0<r
  · apply (baur_mode_contDiff_two hf m).contDiffAt.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with s hs
    simp [baurPositiveCoeff,show 0<s from hs]
  · have hrl:r<l := (le_of_not_gt hr).trans_lt hl
    apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hrl] with s hs
    exact baur_positive_coeff_left_zero f m hL hs.le

def baurModeRe (f:ℂ→ℂ) (m:ℤ) (r:ℝ) := (baurPositiveCoeff f m r).re
def baurModeIm (f:ℂ→ℂ) (m:ℤ) (r:ℝ) := (baurPositiveCoeff f m r).im

theorem baur_mode_components_deriv {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f) (m:ℤ) {r:ℝ} (hr:0<r):
    deriv (baurModeRe f m) r=(baurModeCoeffD f m r).re ∧
    deriv (baurModeIm f m) r=(baurModeCoeffD f m r).im := by
  have H : HasDerivAt (baurPositiveCoeff f m) (baurModeCoeffD f m r) r := by
    apply (baur_mode_hasDerivAt hf m r).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with s hs
    simp [baurPositiveCoeff,show 0<s from hs]
  exact ⟨((Complex.reCLM.hasFDerivAt.comp_hasDerivAt r H)).deriv,
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt r H)).deriv⟩

theorem baur_mode_components_square (f:ℂ→ℂ) (m:ℤ) {r:ℝ} (hr:0<r):
    ‖baurModeCoeff f m r‖^2=(baurModeRe f m r)^2+(baurModeIm f m r)^2 := by
  unfold baurModeRe baurModeIm baurPositiveCoeff
  rw [if_pos hr,Complex.sq_norm]
  simp [Complex.normSq_apply,pow_two]

theorem baur_mode_energy_components {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f) (B:ℝ) (m:ℤ) {r:ℝ} (hr:0<r):
    baurModeEnergy B f m r=((deriv (baurModeRe f m) r)^2+(baurSignedSlope B m r)^2*(baurModeRe f m r)^2)+
      ((deriv (baurModeIm f m) r)^2+(baurSignedSlope B m r)^2*(baurModeIm f m r)^2) := by
  unfold baurModeEnergy
  rw [baur_mode_components_square f m hr,(baur_mode_components_deriv hf m hr).1,
    (baur_mode_components_deriv hf m hr).2,Complex.sq_norm]
  rw [Complex.normSq_apply]
  ring

theorem baur_sector_components {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f) (B:ℝ) (m:ℤ) {l u:ℝ}
    (hl:0<l) (hlu:l≤u) (hL:∀ z:ℂ,‖z‖≤l→f z=0):
    baurSectorMass f l u m=baurRealSectorMass l u (baurModeRe f m)+baurRealSectorMass l u (baurModeIm f m) ∧
    baurSectorEnergy B f l u m=baurRealSectorEnergy B m l u (baurModeRe f m)+baurRealSectorEnergy B m l u (baurModeIm f m) := by
  have hP:=baur_positive_coeff_smooth hf m hl hL
  have hR:ContDiff ℝ 2 (baurModeRe f m) := Complex.reCLM.contDiff.comp hP
  have hI:ContDiff ℝ 2 (baurModeIm f m) := Complex.imCLM.contDiff.comp hP
  have hNR:IntervalIntegrable (fun r=>baurModeRe f m r^2*r) volume l u :=
    ((hR.continuous.pow 2).mul continuous_id).intervalIntegrable _ _
  have hNI:IntervalIntegrable (fun r=>baurModeIm f m r^2*r) volume l u :=
    ((hI.continuous.pow 2).mul continuous_id).intervalIntegrable _ _
  have hS:ContinuousOn (baurSignedSlope B m) (Icc l u) :=
    (continuousOn_const.div continuousOn_id (fun r hr=>(hl.trans_le hr.1).ne')).sub
      ((continuousOn_const.mul continuousOn_id).div_const 2)
  have hER:IntervalIntegrable (fun r=>((deriv (baurModeRe f m) r)^2+(baurSignedSlope B m r)^2*(baurModeRe f m r)^2)*r) volume l u := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hlu]
    exact ((((hR.continuous_deriv (by norm_num)).continuousOn.pow 2).add
      ((hS.pow 2).mul (hR.continuous.continuousOn.pow 2))).mul continuousOn_id)
  have hEI:IntervalIntegrable (fun r=>((deriv (baurModeIm f m) r)^2+(baurSignedSlope B m r)^2*(baurModeIm f m r)^2)*r) volume l u := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hlu]
    exact ((((hI.continuous_deriv (by norm_num)).continuousOn.pow 2).add
      ((hS.pow 2).mul (hI.continuous.continuousOn.pow 2))).mul continuousOn_id)
  constructor
  · unfold baurSectorMass baurRealSectorMass
    rw [←intervalIntegral.integral_add hNR hNI]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hlu] at hr
    dsimp only
    rw [baur_mode_components_square f m (hl.trans_le hr.1)]
    ring
  · unfold baurSectorEnergy baurRealSectorEnergy
    rw [←intervalIntegral.integral_add hER hEI]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hlu] at hr
    dsimp only
    rw [baur_mode_energy_components hf B m (hl.trans_le hr.1)]
    ring

theorem baur_complex_disk_sector_lower (B:ℝ) (hB:0<B) (k:ℕ) {β ν:ℝ}
    (E:ActualPositiveRadialEigen k β ν) (hν:ν≤1) (hE:E.v=baurKummer k ν)
    {a b:ℝ} (ha:0<a) (hab:a≤b) (hb:b<β) (m:ℤ) {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f)
    (hL:∀ z:ℂ,‖z‖≤actualRadius B a→f z=0) (hR:∀ z:ℂ,actualRadius B b≤‖z‖→f z=0)
    (hNode:0≤m→m.toNat<k→baurModeCoeff f m (actualRadius B (actualDiskNode m.toNat))=0):
    (B+2*B*ν)*baurSectorMass f (actualRadius B a) (actualRadius B b) m≤
      baurSectorEnergy B f (actualRadius B a) (actualRadius B b) m := by
  have hl:0<actualRadius B a:=actual_radius_positive B a hB ha
  have hlu:=actual_radius_monotone B hB hab
  have hP:=baur_positive_coeff_smooth hf m hl hL
  have hRc:ContDiff ℝ 2 (baurModeRe f m) := Complex.reCLM.contDiff.comp hP
  have hIc:ContDiff ℝ 2 (baurModeIm f m) := Complex.imCLM.contDiff.comp hP
  have hRLeft:∀ r≤actualRadius B a,baurModeRe f m r=0 := by
    intro r hr;unfold baurModeRe;rw [baur_positive_coeff_left_zero f m hL hr];rfl
  have hILeft:∀ r≤actualRadius B a,baurModeIm f m r=0 := by
    intro r hr;unfold baurModeIm;rw [baur_positive_coeff_left_zero f m hL hr];rfl
  have hRRight:∀ r≥actualRadius B b,baurModeRe f m r=0 := by
    intro r hr;unfold baurModeRe;rw [baur_positive_coeff_right_zero f m (hl.trans_le hlu) hR hr];rfl
  have hIRight:∀ r≥actualRadius B b,baurModeIm f m r=0 := by
    intro r hr;unfold baurModeIm;rw [baur_positive_coeff_right_zero f m (hl.trans_le hlu) hR hr];rfl
  have hRnode:0≤m→m.toNat<k→baurModeRe f m (actualRadius B (actualDiskNode m.toNat))=0 := by
    intro hm hk
    unfold baurModeRe baurPositiveCoeff
    rw [if_pos (actual_radius_positive B _ hB (actual_disk_node_pos _)),hNode hm hk]
    rfl
  have hInode:0≤m→m.toNat<k→baurModeIm f m (actualRadius B (actualDiskNode m.toNat))=0 := by
    intro hm hk
    unfold baurModeIm baurPositiveCoeff
    rw [if_pos (actual_radius_positive B _ hB (actual_disk_node_pos _)),hNode hm hk]
    rfl
  have H1:=baur_real_disk_sector_lower B hB k E hν hE ha hab hb m hRc hRLeft hRRight hRnode
  have H2:=baur_real_disk_sector_lower B hB k E hν hE ha hab hb m hIc hILeft hIRight hInode
  have H:=baur_sector_components hf B m hl hlu hL
  rw [H.1,H.2]
  linarith

#print axioms baur_positive_coeff_smooth
#print axioms baur_sector_components
#print axioms baur_complex_disk_sector_lower
end BaurAnnulus
