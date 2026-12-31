import BaurInteriorLipschitzCore
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace BaurAnnulus
set_option maxHeartbeats 1800000

def baurAnnularRadialCutoff (l u t r:ℝ):ℝ :=
  Real.smoothTransition ((r-l)*t-1)*Real.smoothTransition ((u-r)*t-1)

def baurAnnularCutoff (l u t:ℝ) (z:ℂ):ℝ := baurAnnularRadialCutoff l u t ‖z‖

theorem baur_annular_cutoff_bounds (l u t:ℝ) (z:ℂ):
    0≤baurAnnularCutoff l u t z ∧ baurAnnularCutoff l u t z≤1 := by
  unfold baurAnnularCutoff baurAnnularRadialCutoff
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩

theorem baur_annular_cutoff_zero_left {l u t:ℝ} (ht:0<t) {z:ℂ} (hz:‖z‖≤l+1/t):
    baurAnnularCutoff l u t z=0 := by
  unfold baurAnnularCutoff baurAnnularRadialCutoff
  have H:(‖z‖-l)*t≤1 := (le_div_iff₀ ht).mp (by linarith)
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : (‖z‖-l)*t-1≤0),zero_mul]

theorem baur_annular_cutoff_zero_right {l u t:ℝ} (ht:0<t) {z:ℂ} (hz:u-1/t≤‖z‖):
    baurAnnularCutoff l u t z=0 := by
  unfold baurAnnularCutoff baurAnnularRadialCutoff
  have H:(u-‖z‖)*t≤1 := (le_div_iff₀ ht).mp (by linarith)
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : (u-‖z‖)*t-1≤0),mul_zero]

theorem baur_annular_cutoff_one {l u t:ℝ} (ht:0<t) {z:ℂ}
    (hL:l+2/t≤‖z‖) (hR:‖z‖≤u-2/t):
    baurAnnularCutoff l u t z=1 := by
  unfold baurAnnularCutoff baurAnnularRadialCutoff
  have H1:2≤(‖z‖-l)*t := (div_le_iff₀ ht).mp (by linarith)
  have H2:2≤(u-‖z‖)*t := (div_le_iff₀ ht).mp (by linarith)
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1≤(‖z‖-l)*t-1),
    Real.smoothTransition.one_of_one_le (by linarith : 1≤(u-‖z‖)*t-1),mul_one]

theorem baur_annular_radial_cutoff_smooth (l u t:ℝ):
    ContDiff ℝ (↑(⊤:ℕ∞)) (baurAnnularRadialCutoff l u t) := by
  unfold baurAnnularRadialCutoff
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem baur_annular_cutoff_smooth {l u t:ℝ} (hl:0<l) (ht:0<t):
    ContDiff ℝ (↑(⊤:ℕ∞)) (baurAnnularCutoff l u t) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz:z=0
  · subst z
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (show 0<l+1/t by positivity)] with w hw
    have H:‖w‖<l+1/t:=by simpa [Metric.mem_ball,dist_zero_right] using hw
    exact baur_annular_cutoff_zero_left ht H.le
  · exact (baur_annular_radial_cutoff_smooth l u t).contDiffAt.comp z (baur_complex_norm_contDiffAt hz)

theorem baur_annular_cutoff_support {l u t:ℝ} (hl:0<l) (ht:0<t):
    tsupport (baurAnnularCutoff l u t)⊆actualAnnulus l u := by
  have hs:Function.support (baurAnnularCutoff l u t)⊆ (fun z:ℂ=>‖z‖) ⁻¹' Icc (l+1/t) (u-1/t) := by
    intro z hz
    change l+1/t≤‖z‖ ∧ ‖z‖≤u-1/t
    constructor
    · by_contra! H
      exact hz (baur_annular_cutoff_zero_left ht H.le)
    · by_contra! H
      exact hz (baur_annular_cutoff_zero_right ht H.le)
  apply (closure_minimal hs (isClosed_Icc.preimage continuous_norm)).trans
  intro z hz
  change l<‖z‖∧‖z‖<u
  have hD:0<(1:ℝ)/t:=by positivity
  exact ⟨by linarith [hz.1],by linarith [hz.2]⟩

theorem baur_annular_cutoff_compact {l u t:ℝ} (hl:0<l) (ht:0<t):
    HasCompactSupport (baurAnnularCutoff l u t) := by
  apply (isCompact_closedBall (0:ℂ) u).of_isClosed_subset isClosed_closure
  intro z hz
  have H := baur_annular_cutoff_support hl ht hz
  simpa [Metric.mem_closedBall,dist_zero_right] using H.2.le

theorem baur_annular_radial_cutoff_derivative (l u t r:ℝ):
    HasDerivAt (baurAnnularRadialCutoff l u t)
      (deriv Real.smoothTransition ((r-l)*t-1)*t*Real.smoothTransition ((u-r)*t-1)+
        Real.smoothTransition ((r-l)*t-1)*(deriv Real.smoothTransition ((u-r)*t-1)*(-t))) r := by
  have h1:HasDerivAt (fun r:ℝ=>(r-l)*t-1) t r := by simpa using (((hasDerivAt_id r).sub_const l).mul_const t).sub_const 1
  have h2:HasDerivAt (fun r:ℝ=>(u-r)*t-1) (-t) r := by simpa using (((hasDerivAt_id r).const_sub u).mul_const t).sub_const 1
  have d1:=((Real.smoothTransition.contDiff (n:=1)).differentiable le_rfl ((r-l)*t-1)).hasDerivAt.comp r h1
  have d2:=((Real.smoothTransition.contDiff (n:=1)).differentiable le_rfl ((u-r)*t-1)).hasDerivAt.comp r h2
  convert d1.mul d2 using 1

theorem baur_annular_radial_deriv_bound (l u t r M:ℝ) (ht:0<t) (hM:0≤M)
    (hMb:∀ x,|deriv Real.smoothTransition x|≤M):
    |deriv (baurAnnularRadialCutoff l u t) r|≤2*M*t := by
  rw [(baur_annular_radial_cutoff_derivative l u t r).deriv]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos ht,
    abs_of_nonneg (Real.smoothTransition.nonneg ((u-r)*t-1)),
    abs_of_nonneg (Real.smoothTransition.nonneg ((r-l)*t-1))]
  have H1:=mul_le_mul_of_nonneg_right (hMb ((r-l)*t-1)) ht.le
  have H2:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hMb ((u-r)*t-1)) ht.le)
    (Real.smoothTransition.nonneg ((r-l)*t-1))
  have H3:=mul_le_of_le_one_right (mul_nonneg hM ht.le) (Real.smoothTransition.le_one ((u-r)*t-1))
  have H4:=mul_le_of_le_one_left (mul_nonneg hM ht.le) (Real.smoothTransition.le_one ((r-l)*t-1))
  have H5:= (mul_le_mul_of_nonneg_right H1 (Real.smoothTransition.nonneg ((u-r)*t-1))).trans H3
  exact by linarith [H2.trans H4,H5]

theorem baur_annular_cutoff_deriv_bound {l u t M:ℝ} (hl:0<l) (ht:0<t) (hM:0≤M)
    (hMb:∀ x,|deriv Real.smoothTransition x|≤M) (z v:ℂ):
    |fderiv ℝ (baurAnnularCutoff l u t) z v|≤2*M*t*‖v‖ := by
  by_cases hz:z=0
  · subst z
    have H:baurAnnularCutoff l u t=ᶠ[𝓝 (0:ℂ)] (0:ℂ→ℝ):=by
      filter_upwards [Metric.ball_mem_nhds (0:ℂ) (show 0<l+1/t by positivity)] with w hw
      have H:‖w‖<l+1/t:=by simpa [Metric.mem_ball,dist_zero_right] using hw
      exact baur_annular_cutoff_zero_left ht H.le
    have hD:fderiv ℝ (baurAnnularCutoff l u t) 0=0:=by simpa using H.fderiv_eq
    rw [hD]
    simp only [ContinuousLinearMap.zero_apply,abs_zero]
    positivity
  · have hD:HasFDerivAt (baurAnnularCutoff l u t)
      (deriv (baurAnnularRadialCutoff l u t) ‖z‖ • fderiv ℝ (fun w:ℂ=>‖w‖) z) z :=
      ((baur_annular_radial_cutoff_derivative l u t ‖z‖).deriv ▸ baur_annular_radial_cutoff_derivative l u t ‖z‖).comp_hasFDerivAt z
        (actual_complex_norm_differentiable z hz).hasFDerivAt
    rw [hD.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul,abs_mul]
    have hh:|fderiv ℝ (fun w:ℂ=>‖w‖) z v|≤‖v‖ := by
      rw [←Real.norm_eq_abs]
      have hb:=norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_norm:LipschitzWith 1 (norm:ℂ→ℝ)) (x₀:=z)
      exact ((fderiv ℝ (fun w:ℂ=>‖w‖) z).le_opNorm v).trans
        (by simpa using (mul_le_mul_of_nonneg_right hb (norm_nonneg v)))
    exact mul_le_mul (baur_annular_radial_deriv_bound l u t ‖z‖ M ht hM hMb) hh (abs_nonneg _) (by positivity)

theorem baur_annular_cutoff_eventually_one {l u:ℝ} {z:ℂ} (hz:z∈actualAnnulus l u):
    ∀ᶠ n:ℕ in atTop,baurAnnularCutoff l u (baurPunctureTime n) z=1 := by
  have hL:0<‖z‖-l:=sub_pos.mpr hz.1
  have hR:0<u-‖z‖:=sub_pos.mpr hz.2
  filter_upwards [baur_puncture_time_tendsto.eventually_ge_atTop (max (2/(‖z‖-l)) (2/(u-‖z‖)))] with n hn
  have ht:=baur_puncture_time_pos n
  have h1:(2:ℝ)/baurPunctureTime n≤‖z‖-l := (div_le_iff₀ ht).mpr
    (by have H:2/(‖z‖-l)≤baurPunctureTime n:=(le_max_left _ _).trans hn
        have T:2≤baurPunctureTime n*(‖z‖-l):=(div_le_iff₀ hL).mp H
        nlinarith)
  have h2:(2:ℝ)/baurPunctureTime n≤u-‖z‖ := (div_le_iff₀ ht).mpr
    (by have H:2/(u-‖z‖)≤baurPunctureTime n:=(le_max_right _ _).trans hn
        have T:2≤baurPunctureTime n*(u-‖z‖):=(div_le_iff₀ hR).mp H
        nlinarith)
  exact baur_annular_cutoff_one ht (by linarith) (by linarith)

#print axioms baur_annular_cutoff_smooth
#print axioms baur_annular_cutoff_support
#print axioms baur_annular_cutoff_deriv_bound
#print axioms baur_annular_cutoff_eventually_one
end BaurAnnulus
