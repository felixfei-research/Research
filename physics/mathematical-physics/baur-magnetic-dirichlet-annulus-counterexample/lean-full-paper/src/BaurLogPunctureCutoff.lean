import BaurDiskCodimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
noncomputable section
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology ENNReal NNReal
namespace BaurAnnulus
set_option maxHeartbeats 1800000

theorem baur_transition_deriv_bounded : ∃ M:ℝ,0≤M ∧ ∀ x:ℝ,|deriv Real.smoothTransition x|≤M := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n:=2)).continuous_deriv (by norm_num)
  obtain ⟨M,hM⟩:BddAbove ((fun x=>|deriv Real.smoothTransition x|) '' Icc (0:ℝ) 1) :=
    isCompact_Icc.bddAbove_image hc.abs.continuousOn
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro x
  by_cases hx:x∈Icc (0:ℝ) 1
  · exact (hM (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  · have H: x<0 ∨ 1<x := by
      simp only [mem_Icc,not_and_or,not_le] at hx;exact hx
    rcases H with hx|hx
    · have E : Real.smoothTransition=ᶠ[𝓝 x] (0:ℝ→ℝ) := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      have hd:deriv Real.smoothTransition x=0:=by simpa using E.deriv_eq
      simp [hd]
    · have E : Real.smoothTransition=ᶠ[𝓝 x] (fun _=>1) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      have hd:deriv Real.smoothTransition x=0:=by simpa using E.deriv_eq
      simp [hd]

def baurLogCutoff (t:ℝ) (z:ℂ) :=
  if z=0 then 0 else Real.smoothTransition (2+Real.log ‖z‖/t)

theorem baur_log_cutoff_inside {t:ℝ} (ht:0<t) {z:ℂ} (hz:‖z‖≤Real.exp (-2*t)):
    baurLogCutoff t z=0 := by
  unfold baurLogCutoff
  split_ifs with h
  · rfl
  · apply Real.smoothTransition.zero_of_nonpos
    have hlog := Real.log_le_log (norm_pos_iff.mpr h) hz
    rw [Real.log_exp] at hlog
    have H : Real.log ‖z‖/t≤ -2 := (div_le_iff₀ ht).mpr (by linarith)
    linarith

theorem baur_log_cutoff_outside {t:ℝ} (ht:0<t) {z:ℂ} (hz:Real.exp (-t)≤‖z‖):
    baurLogCutoff t z=1 := by
  have hnorm:0<‖z‖:=(Real.exp_pos _).trans_le hz
  rw [baurLogCutoff,if_neg (norm_pos_iff.mp hnorm)]
  apply Real.smoothTransition.one_of_one_le
  have hlog:=Real.log_le_log (Real.exp_pos (-t)) hz
  rw [Real.log_exp] at hlog
  have H : -1≤Real.log ‖z‖/t:=(le_div_iff₀ ht).mpr (by linarith)
  linarith

theorem baur_log_cutoff_bounds (t:ℝ) (z:ℂ):0≤baurLogCutoff t z ∧ baurLogCutoff t z≤1 := by
  unfold baurLogCutoff
  split_ifs
  · norm_num
  · exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem baur_complex_norm_contDiffAt {z:ℂ} (hz:z≠0) :
    ContDiffAt ℝ (↑(⊤:ℕ∞)) (fun w:ℂ=>‖w‖) z := by
  have h:ContDiff ℝ (↑(⊤:ℕ∞)) Complex.normSq := by
    rw [show Complex.normSq=(fun w:ℂ=>w.re*w.re+w.im*w.im) from funext Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact h.contDiffAt.sqrt (Complex.normSq_pos.mpr hz).ne'

theorem baur_log_cutoff_smooth {t:ℝ} (ht:0<t):ContDiff ℝ (↑(⊤:ℕ∞)) (baurLogCutoff t) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz:z=0
  · subst z
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (Real.exp_pos (-2*t))] with w hw
    apply baur_log_cutoff_inside ht
    have H:‖w‖<Real.exp (-2*t):=by simpa [Metric.mem_ball,dist_zero_right] using hw
    exact H.le
  · have hn:=baur_complex_norm_contDiffAt hz
    have hlog:=hn.log (norm_ne_zero_iff.mpr hz)
    have h := Real.smoothTransition.contDiffAt.comp z ((contDiffAt_const (c:=(2:ℝ))).add (hlog.div_const t))
    apply h.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hz] with w hw
    simp [baurLogCutoff,hw]

theorem baur_log_cutoff_derivative_formula {t:ℝ} (ht:0<t) {z:ℂ} (hz:z≠0) (v:ℂ):
    fderiv ℝ (baurLogCutoff t) z v =
      deriv Real.smoothTransition (2+Real.log ‖z‖/t) * ((fderiv ℝ (fun w:ℂ=>‖w‖) z v)/(‖z‖*t)) := by
  have hn:=actual_complex_norm_differentiable z hz
  have hlog:=hn.hasFDerivAt.log (norm_ne_zero_iff.mpr hz)
  have hs := (Real.smoothTransition.contDiff (n:=1) |>.differentiable le_rfl (2+Real.log ‖z‖/t)).hasDerivAt
  have hA : HasFDerivAt (fun w:ℂ=>2+Real.log ‖w‖/t) (t⁻¹ • (‖z‖⁻¹ • fderiv ℝ (fun w:ℂ=>‖w‖) z)) z := by
    convert (hasFDerivAt_const (2:ℝ) z).add (hlog.const_smul t⁻¹) using 1
    · funext w; simp [div_eq_mul_inv,mul_comm]
    · simp
  have H := hs.comp_hasFDerivAt z hA
  have he : baurLogCutoff t=ᶠ[𝓝 z] (fun w=>Real.smoothTransition (2+Real.log ‖w‖/t)) := by
    filter_upwards [eventually_ne_nhds hz] with w hw
    simp [baurLogCutoff,hw]
  rw [he.fderiv_eq]
  change (fderiv ℝ (Real.smoothTransition ∘ fun w:ℂ=>2+Real.log ‖w‖/t) z) v = _
  rw [H.fderiv]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_inv_rev]
  ring

theorem baur_log_cutoff_deriv_bound {t M:ℝ} (ht:0<t) (hM:0≤M)
    (hMb:∀ x:ℝ,|deriv Real.smoothTransition x|≤M) {z:ℂ} (hz:z≠0) (v:ℂ):
    |fderiv ℝ (baurLogCutoff t) z v|≤M*‖v‖/(‖z‖*t) := by
  rw [baur_log_cutoff_derivative_formula ht hz v,abs_mul,abs_div,abs_of_pos (mul_pos (norm_pos_iff.mpr hz) ht)]
  have hh:|fderiv ℝ (fun w:ℂ=>‖w‖) z v|≤‖v‖ := by
    rw [←Real.norm_eq_abs]
    exact ((fderiv ℝ (fun w:ℂ=>‖w‖) z).le_opNorm v).trans
      (by
        have hb := norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_norm:LipschitzWith 1 (norm:ℂ→ℝ)) (x₀:=z)
        simpa using (mul_le_mul_of_nonneg_right hb (norm_nonneg v)))
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul (hMb _) hh (abs_nonneg _) hM) (by positivity)

theorem baur_log_cutoff_deriv_zero {t:ℝ} (ht:0<t) {z:ℂ}
    (hz:‖z‖ < Real.exp (-2*t) ∨ Real.exp (-t)<‖z‖):
    fderiv ℝ (baurLogCutoff t) z=0 := by
  rcases hz with h|h
  · have E:baurLogCutoff t=ᶠ[𝓝 z] (0:ℂ→ℝ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with w hw
      exact baur_log_cutoff_inside ht hw.le
    simpa using E.fderiv_eq
  · have E:baurLogCutoff t=ᶠ[𝓝 z] (fun _=>1) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with w hw
      exact baur_log_cutoff_outside ht hw.le
    simpa using E.fderiv_eq

#print axioms baur_transition_deriv_bounded
#print axioms baur_log_cutoff_smooth
#print axioms baur_log_cutoff_deriv_bound
#print axioms baur_log_cutoff_deriv_zero
end BaurAnnulus
