import BaurLogPunctureEnergy
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace BaurAnnulus
set_option maxHeartbeats 1800000

theorem baur_plane_ToLp_sub {f g:ℂ→ℂ} (hf:MemLp f 2 volume) (hg:MemLp g 2 volume):
    baurPlaneToLp (f-g)=baurPlaneToLp f-baurPlaneToLp g := by
  unfold baurPlaneToLp
  rw [dif_pos (hf.sub hg),dif_pos hf,dif_pos hg,MemLp.toLp_sub]

theorem baur_plane_Lp_tendsto_square {F:ℕ→ℂ→ℂ} {f:ℂ→ℂ}
    (hF:∀ n,MemLp (F n) 2 volume) (hf:MemLp f 2 volume)
    (h: Tendsto (fun n=>∫ z:ℂ,‖F n z-f z‖^2) atTop (𝓝 0)):
    Tendsto (fun n=>baurPlaneToLp (F n)) atTop (𝓝 (baurPlaneToLp f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have H:=Real.continuous_sqrt.continuousAt.tendsto.comp h
  simp only [Real.sqrt_zero,Function.comp_def] at H
  convert H using 1
  funext n
  rw [←baur_plane_ToLp_sub (hF n) hf]
  change ‖baurPlaneToLp (F n-f)‖=Real.sqrt (∫ z:ℂ,‖(F n-f) z‖^2)
  rw [←baur_plane_ToLp_square ((hF n).sub hf),Real.sqrt_sq (norm_nonneg _)]

def baurPunctureTime (n:ℕ):ℝ:=(n:ℝ)+1

theorem baur_puncture_time_pos (n:ℕ):0<baurPunctureTime n := by unfold baurPunctureTime;positivity
theorem baur_puncture_time_tendsto : Tendsto baurPunctureTime atTop atTop :=
  (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add tendsto_const_nhds

theorem baur_log_cutoff_eventually_one {z:ℂ} (hz:z≠0):
    ∀ᶠ n:ℕ in atTop,baurLogCutoff (baurPunctureTime n) z=1 := by
  have hT:=baur_puncture_time_tendsto
  have hE:∀ᶠ n:ℕ in atTop,-Real.log ‖z‖≤baurPunctureTime n := hT.eventually_ge_atTop _
  filter_upwards [hE] with n hn
  apply baur_log_cutoff_outside (baur_puncture_time_pos n)
  rw [←Real.exp_log (norm_pos_iff.mpr hz)]
  exact Real.exp_le_exp.mpr (by linarith)

def baurPunctured (n:ℕ) (f:ℂ→ℂ) (z:ℂ):ℂ:=(baurLogCutoff (baurPunctureTime n) z:ℂ)*f z

theorem baur_punctured_smooth {f:ℂ→ℂ} (hf:ContDiff ℝ (↑(⊤:ℕ∞)) f) (n:ℕ):
    ContDiff ℝ (↑(⊤:ℕ∞)) (baurPunctured n f) :=
  (Complex.ofRealCLM.contDiff.comp (baur_log_cutoff_smooth (baur_puncture_time_pos n))).mul hf

theorem baur_punctured_compact {f:ℂ→ℂ} (hc:HasCompactSupport f) (n:ℕ):
    HasCompactSupport (baurPunctured n f) := hc.mul_left

theorem baur_punctured_tsupport {f:ℂ→ℂ} (n:ℕ):tsupport (baurPunctured n f)⊆tsupport f := by
  apply closure_mono
  intro z hz
  by_contra H
  exact hz (by simp [baurPunctured,Function.notMem_support.mp H])

theorem baur_punctured_zero_inner (n:ℕ) (f:ℂ→ℂ) {z:ℂ}
    (hz:‖z‖≤Real.exp (-2*baurPunctureTime n)):baurPunctured n f z=0 := by
  simp [baurPunctured,baur_log_cutoff_inside (baur_puncture_time_pos n) hz]

theorem baur_punctured_memLp {f:ℂ→ℂ} (hf:MemLp f 2 volume) (n:ℕ):
    MemLp (baurPunctured n f) 2 volume := by
  apply hf.mono
  · exact ((Complex.continuous_ofReal.comp (baur_log_cutoff_smooth (baur_puncture_time_pos n)).continuous).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  · apply ae_of_all _
    intro z
    unfold baurPunctured
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (baur_log_cutoff_bounds _ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (baur_log_cutoff_bounds _ _).2

theorem baur_punctured_L2_tendsto {f:ℂ→ℂ} (hf:MemLp f 2 volume):
    Tendsto (fun n=>baurPlaneToLp (baurPunctured n f)) atTop (𝓝 (baurPlaneToLp f)) := by
  apply baur_plane_Lp_tendsto_square (fun n=>baur_punctured_memLp hf n) hf
  have hI:Integrable (fun z:ℂ=>‖f z‖^2) := hf.integrable_norm_pow (p:=2) (by norm_num)
  have H:=MeasureTheory.tendsto_integral_of_dominated_convergence (fun z:ℂ=>‖f z‖^2)
    (F:=fun n z=>‖baurPunctured n f z-f z‖^2) (f:=fun _=>0)
    (fun n=>((baur_punctured_memLp hf n).sub hf).aestronglyMeasurable.norm.pow 2) hI ?_ ?_
  · simpa using H
  · intro n
    apply ae_of_all _
    intro z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hEq:baurPunctured n f z-f z=((baurLogCutoff (baurPunctureTime n) z:ℂ)-1)*f z := by unfold baurPunctured;ring
    rw [hEq,norm_mul,show ((baurLogCutoff (baurPunctureTime n) z:ℂ)-1)=
      ((baurLogCutoff (baurPunctureTime n) z-1:ℝ):ℂ) by push_cast;ring,Complex.norm_real,Real.norm_eq_abs]
    have hb:=baur_log_cutoff_bounds (baurPunctureTime n) z
    rw [abs_of_nonpos (sub_nonpos.mpr hb.2)]
    exact pow_le_pow_left₀ (mul_nonneg (neg_nonneg.mpr (sub_nonpos.mpr hb.2)) (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hb.1])) 2
  · have h0 : ∀ᵐ z:ℂ ∂volume,z≠0 := by rw [ae_iff];simp [measure_singleton]
    filter_upwards [h0] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [baur_log_cutoff_eventually_one hz] with n hn
    simp [baurPunctured,hn]

theorem baur_punctured_magD {f:ℂ→ℂ} (hf:Differentiable ℝ f) (B:ℝ) (n:ℕ) (z v:ℂ):
    baurMagD B (baurPunctured n f) v z =
      baurPunctured n (baurMagD B f v) z+
        (-Complex.I*(fderiv ℝ (baurLogCutoff (baurPunctureTime n)) z v:ℂ))*f z := by
  let χ:=baurLogCutoff (baurPunctureTime n)
  have hχ:= (baur_log_cutoff_smooth (baur_puncture_time_pos n)).differentiable
    (WithTop.coe_le_coe.mpr (show (1:ℕ∞)≤⊤ from le_top))
  have H := (Complex.ofRealCLM.hasFDerivAt.comp z (hχ z).hasFDerivAt).mul (hf z).hasFDerivAt
  unfold baurMagD baurPunctured actualMagneticDirectional
  change -Complex.I*fderiv ℝ (fun w:ℂ=>(χ w:ℂ)*f w) z v+_ = _
  change -Complex.I*fderiv ℝ ((⇑Complex.ofRealCLM ∘ baurLogCutoff (baurPunctureTime n))*f) z v+_ = _
  rw [H.fderiv]
  simp only [Function.comp_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply]
  ring

#print axioms baur_plane_Lp_tendsto_square
#print axioms baur_punctured_smooth
#print axioms baur_punctured_tsupport
#print axioms baur_punctured_L2_tendsto
#print axioms baur_punctured_magD
end BaurAnnulus
