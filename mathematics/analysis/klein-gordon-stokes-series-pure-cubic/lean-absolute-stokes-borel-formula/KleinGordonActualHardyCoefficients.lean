import KleinGordonAngularHardyMajorant

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral Finset
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 7000000

noncomputable def derivativeTaylorCoefficient (c : ℕ→ℂ) (n : ℤ) (m : ℕ) : ℂ :=
  ((m+1:ℕ):ℂ)*borelSource c (constructedBorel c) (m+1) n

theorem derivativeModeSeries_evaluation (c : ℕ→ℂ) (n : ℤ) (m : ℕ) (z : ℂ) :
    derivativeModeSeries c n m (fun _=>z)=z^m*derivativeTaylorCoefficient c n m := by
  have hm := ContinuousMultilinearMap.mkPiRing_apply_one_eq_self (derivativeModeSeries c n m)
  rw [←hm,ContinuousMultilinearMap.mkPiRing_apply,derivativeModeSeries_coeff]
  simp [Finset.prod_const,smul_eq_mul,derivativeTaylorCoefficient]

noncomputable def radialCircle (r θ : ℝ) : ℂ := (r:ℂ)*circleChar 1 θ

theorem radialCircle_norm (r θ : ℝ) (hr : 0≤r) : ‖radialCircle r θ‖=r := by
  rw [radialCircle,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,circleChar_norm,mul_one]

theorem radialCircle_pow (r θ : ℝ) (m : ℕ) :
    (radialCircle r θ)^m=(r:ℂ)^m*circleChar (m:ℤ) θ := by
  rw [radialCircle,mul_pow]
  unfold circleChar
  rw [←Complex.exp_nat_mul]
  push_cast
  congr 2 <;> ring

/-- Uniform radial L² coefficient bound for the actual full nonlinear source
derivative up to the first resonance. The integrable angular majorant comes
from both pole derivative estimates, not an assumed Hardy-space hypothesis. -/
theorem actual_derivative_hardy_bound (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (n : ℤ) :
    ∃ B : ℝ,0≤B ∧ ∀ r : ℝ, 1 ≤ r → r < firstOddResonance → ∀ N : ℕ,
      (∑ m ∈ range N,‖derivativeTaylorCoefficient c n m‖^2*r^(2*m))≤ B := by
  let μ : ℂ := (firstOddResonance:ℂ)
  let G := nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc)
  obtain ⟨L,hL,hD⟩ := actual_source_two_pole_deriv_log c C q hc3 hC hq hc
  let A := 4*((2/Real.pi)^(-(1/4):ℝ))
  let g : ℝ→ℝ := fun θ=>L*(1+A*anglePowers θ)
  have hg0 : ∀ θ,0≤g θ := fun θ=>by
    dsimp [g]
    exact mul_nonneg hL (add_nonneg zero_le_one (mul_nonneg (by dsimp [A];positivity) (anglePowers_nonnegative θ)))
  have hi : IntervalIntegrable (fun θ=>(g θ+1)^2) volume 0 (2*Real.pi) := by
    convert anglePowers_majorant_integrable (L+1) (L*A) using 1
    funext θ
    dsimp [g]
    ring
  let B := (∫ θ : ℝ in 0..2*Real.pi,(g θ+1)^2)/(2*Real.pi)
  have hB : 0≤B := div_nonneg (intervalIntegral.integral_nonneg (by positivity) (fun _ _=>sq_nonneg _)) (by positivity)
  refine ⟨B,hB,?_⟩
  intro r hr hrμ N
  have hr0 : 0≤r := by linarith
  let b : ℕ→ℂ := fun m=>(r:ℂ)^m*derivativeTaylorCoefficient c n m
  let F : ℝ→ℂ := fun θ=>deriv G (radialCircle r θ) n
  let ρ : ℝ≥0 := ⟨(r+firstOddResonance)/2,by linarith [firstOddResonance_range.1]⟩
  have hρ : 0<ρ := by exact_mod_cast (show 0<(ρ:ℝ) by dsimp [ρ];linarith [firstOddResonance_range.1])
  have hρμ : (ρ:ℝ)<firstOddResonance := by dsimp [ρ];linarith
  have hP := actual_derivative_mode_power_series c C q hc3 hC hq hc ρ hρ hρμ n
  have hrad : (‖(r:ℂ)‖₊:ℝ≥0∞)<(derivativeModeSeries c n).radius := by
    apply lt_of_lt_of_le _ hP.r_le
    rw [ENNReal.coe_lt_coe]
    change ‖(r:ℂ)‖<(ρ:ℝ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr0]
    dsimp [ρ]
    linarith
  have hb : Summable (fun m=>‖b m‖) := by
    have hb' : (r:ℂ)∈EMetric.ball 0 (derivativeModeSeries c n).radius := by rw [EMetric.mem_ball,edist_zero_eq_enorm];exact hrad
    simpa only [b,derivativeModeSeries_evaluation] using (derivativeModeSeries c n).summable_norm_apply hb'
  have hsum : ∀ θ,HasSum (fun m=>b m*circleChar (m:ℤ) θ) (F θ) := by
    intro θ
    have hn := radialCircle_norm r θ hr0
    have h := actual_derivative_coefficients_inside_disk c C q hc3 hC hq hc (radialCircle r θ) (hn.trans_lt hrμ) n
    convert h using 1
    funext m
    rw [radialCircle_pow]
    unfold b derivativeTaylorCoefficient
    ring
  have hae : ∀ᵐ θ ∂volume.restrict (Icc 0 (2*Real.pi)),
      θ∈Icc 0 (2*Real.pi) ∧ θ≠0 ∧ θ≠Real.pi ∧ θ≠2*Real.pi := by
    have hh : ({0,Real.pi,2*Real.pi}:Set ℝ).Countable := by exact (Set.toFinite _).countable
    have hh' := ae_restrict_of_ae (s:=Icc (0:ℝ) (2*Real.pi)) (hh.ae_notMem volume)
    filter_upwards [ae_restrict_mem measurableSet_Icc,hh'] with θ hθ h
    simpa [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] using And.intro hθ h
  have hFg : ∀ᵐ θ ∂volume.restrict (Icc 0 (2*Real.pi)),‖F θ‖≤g θ := by
    filter_upwards [hae] with θ ⟨hθ,hθ0,hθ1,hθ2⟩
    have hlog := log_sine_quarter_bound θ hθ hθ0 hθ1 hθ2
    let z := radialCircle r θ
    have hn : ‖z‖=r := radialCircle_norm r θ hr0
    have hiZ : z.im=r*Real.sin θ := by
      unfold z radialCircle circleChar
      simp [Complex.mul_im,Complex.exp_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    have hplus : |Real.sin θ|≤‖z-μ‖ := by
      have h := Complex.abs_im_le_norm (z-μ)
      rw [Complex.sub_im,Complex.ofReal_im,sub_zero,hiZ,abs_mul,abs_of_nonneg hr0] at h
      exact (le_mul_of_one_le_left (abs_nonneg _) hr).trans h
    have hminus : |Real.sin θ|≤‖z+μ‖ := by
      have h := Complex.abs_im_le_norm (z+μ)
      rw [Complex.add_im,Complex.ofReal_im,add_zero,hiZ,abs_mul,abs_of_nonneg hr0] at h
      exact (le_mul_of_one_le_left (abs_nonneg _) hr).trans h
    have hD' := hD z (hn.trans_lt hrμ) |Real.sin θ| hlog.1 hplus hminus
    have hCoord : ‖F θ‖≤‖deriv G z‖ := lp.norm_apply_le_norm (by simp) (deriv G z) n
    exact hCoord.trans (hD'.trans (mul_le_mul_of_nonneg_left (by dsimp [A];linarith [hlog.2]) hL))
  have h := circle_bessel_majorant b F g hb hsum hFg (Eventually.of_forall hg0) hi N
  have he : ∀ m : ℕ,‖b m‖^2=‖derivativeTaylorCoefficient c n m‖^2*r^(2*m) := by
    intro m
    unfold b
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr0,mul_pow,←pow_mul,mul_comm m 2,mul_comm]
  simp_rw [he] at h
  exact (le_div_iff₀ (by positivity : 0<2*Real.pi)).2 (by simpa only [mul_comm] using h)

end KGActual
#print axioms KGActual.actual_derivative_hardy_bound
