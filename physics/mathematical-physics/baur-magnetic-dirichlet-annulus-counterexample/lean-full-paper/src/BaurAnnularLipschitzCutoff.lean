import BaurAnnularBoundaryCutoff
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
namespace BaurAnnulus
set_option maxHeartbeats 1800000

def baurAnnularApprox (l u:ℝ) (n:ℕ) (f:ℂ→ℂ) (z:ℂ):ℂ :=
  (baurAnnularCutoff l u (baurPunctureTime n) z:ℂ)*f z

theorem baur_annular_approx_memLp {l u:ℝ} (hl:0<l) (n:ℕ) {f:ℂ→ℂ} (hf:MemLp f 2 volume):
    MemLp (baurAnnularApprox l u n f) 2 volume := by
  apply hf.mono
  · exact (Complex.continuous_ofReal.comp (baur_annular_cutoff_smooth hl (baur_puncture_time_pos n)).continuous).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · apply ae_of_all _
    intro z
    unfold baurAnnularApprox
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (baur_annular_cutoff_bounds _ _ _ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (baur_annular_cutoff_bounds _ _ _ _).2

theorem baur_annular_approx_L2 {l u:ℝ} (hl:0<l) {f:ℂ→ℂ} (hf:MemLp f 2 volume)
    (hs:∀ᵐ z:ℂ ∂volume,z∉actualAnnulus l u→f z=0):
    Tendsto (fun n=>baurPlaneToLp (baurAnnularApprox l u n f)) atTop (𝓝 (baurPlaneToLp f)) := by
  apply baur_plane_Lp_tendsto_square (fun n=>baur_annular_approx_memLp hl n hf) hf
  have hI:Integrable (fun z:ℂ=>‖f z‖^2) := hf.integrable_norm_pow (p:=2) (by norm_num)
  have H:=MeasureTheory.tendsto_integral_of_dominated_convergence (fun z:ℂ=>‖f z‖^2)
    (F:=fun n z=>‖baurAnnularApprox l u n f z-f z‖^2) (f:=fun _=>0)
    (fun n=>((baur_annular_approx_memLp hl n hf).sub hf).aestronglyMeasurable.norm.pow 2) hI ?_ ?_
  · simpa using H
  · intro n
    apply ae_of_all _
    intro z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    let χ:=baurAnnularCutoff l u (baurPunctureTime n) z
    have hEq:baurAnnularApprox l u n f z-f z=((χ:ℂ)-1)*f z := by unfold baurAnnularApprox χ;ring
    rw [hEq,norm_mul,show ((χ:ℂ)-1)=((χ-1:ℝ):ℂ) by push_cast;ring,Complex.norm_real,Real.norm_eq_abs]
    have hb:=baur_annular_cutoff_bounds l u (baurPunctureTime n) z
    change 0≤χ ∧ χ≤1 at hb
    rw [abs_of_nonpos (sub_nonpos.mpr hb.2)]
    exact pow_le_pow_left₀ (mul_nonneg (neg_nonneg.mpr (sub_nonpos.mpr hb.2)) (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hb.1])) 2
  · filter_upwards [hs] with z hz
    by_cases h:z∈actualAnnulus l u
    · apply tendsto_const_nhds.congr'
      filter_upwards [baur_annular_cutoff_eventually_one h] with n hn
      simp [baurAnnularApprox,hn]
    · simp [baurAnnularApprox,hz h]

theorem baur_annular_cutoff_interior_deriv_zero {l u t:ℝ} (ht:0<t) {z:ℂ}
    (hL:l+2/t<‖z‖) (hR:‖z‖<u-2/t):
    fderiv ℝ (baurAnnularCutoff l u t) z=0 := by
  have H: baurAnnularCutoff l u t=ᶠ[𝓝 z] (fun _=>1) := by
    have hN : Tendsto (fun w:ℂ=>‖w‖) (𝓝 z) (𝓝 ‖z‖) := continuous_norm.continuousAt
    filter_upwards [hN (Ioi_mem_nhds hL), hN (Iio_mem_nhds hR)] with w hw hw'
    exact baur_annular_cutoff_one ht (show l+2/t<‖w‖ from hw).le (show ‖w‖<u-2/t from hw').le
  simpa using H.fderiv_eq

theorem baur_annular_approx_magD {l u:ℝ} (hl:0<l) {f:ℂ→ℂ} {z:ℂ} (hf:DifferentiableAt ℝ f z)
    (B:ℝ) (n:ℕ) (v:ℂ):
    baurMagD B (baurAnnularApprox l u n f) v z =
      baurAnnularApprox l u n (baurMagD B f v) z+
        (-Complex.I*(fderiv ℝ (baurAnnularCutoff l u (baurPunctureTime n)) z v:ℂ))*f z := by
  let χ:=baurAnnularCutoff l u (baurPunctureTime n)
  have hχ:= (baur_annular_cutoff_smooth (u:=u) hl (baur_puncture_time_pos n)).differentiable
    (WithTop.coe_le_coe.mpr (show (1:ℕ∞)≤⊤ from le_top))
  have H := (Complex.ofRealCLM.hasFDerivAt.comp z (hχ z).hasFDerivAt).mul hf.hasFDerivAt
  unfold baurMagD baurAnnularApprox actualMagneticDirectional
  change -Complex.I*fderiv ℝ (fun w:ℂ=>(χ w:ℂ)*f w) z v+_ = _
  change -Complex.I*fderiv ℝ ((⇑Complex.ofRealCLM ∘ baurAnnularCutoff l u (baurPunctureTime n))*f) z v+_ = _
  rw [H.fderiv]
  simp only [Function.comp_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply]
  ring

#print axioms baur_annular_approx_L2
#print axioms baur_annular_cutoff_interior_deriv_zero
#print axioms baur_annular_approx_magD
end BaurAnnulus
