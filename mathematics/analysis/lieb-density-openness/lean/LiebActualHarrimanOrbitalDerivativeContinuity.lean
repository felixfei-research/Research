import LiebActualHarrimanOrbitalContinuity

/-! The two literal differentiated Harriman terms converge strongly in
L² at positive mass, with a common phase-rate bound. Thus the same
orbital derivative formula used in the kinetic estimate is continuous,
not a separate formal replacement. -/
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_complex_bounded_product_integrable
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (B V : X→ℂ) (K : ℝ) (hK : 0≤K) (hB : ∀ x,‖B x‖≤K)
    (hBM : AEStronglyMeasurable B μ) (hVM : AEStronglyMeasurable V μ)
    (hVI : Integrable (fun x=>‖V x‖^2) μ) :
    Integrable (fun x=>‖B x*V x‖^2) μ := by
  apply (hVI.const_mul (K^2)).mono' ((hBM.mul hVM).norm.pow 2)
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change ‖B x*V x‖^2≤K^2*‖V x‖^2
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hK).mpr (hB x)) (sq_nonneg _)

theorem actual_L2_addition_from_strong
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] (μ : Measure X)
    (P Q : ℕ→X→H) (p q : X→H)
    (hPM : ∀ n,AEStronglyMeasurable (P n) μ) (hQM : ∀ n,AEStronglyMeasurable (Q n) μ)
    (hpM : AEStronglyMeasurable p μ) (hqM : AEStronglyMeasurable q μ)
    (hPI : ∀ n,Integrable (fun x=>‖P n x‖^2) μ) (hQI : ∀ n,Integrable (fun x=>‖Q n x‖^2) μ)
    (hpI : Integrable (fun x=>‖p x‖^2) μ) (hqI : Integrable (fun x=>‖q x‖^2) μ)
    (hP : Tendsto (fun n=>∫ x,‖P n x-p x‖^2 ∂μ) atTop (𝓝 0))
    (hQ : Tendsto (fun n=>∫ x,‖Q n x-q x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,‖(P n x+Q n x)-(p x+q x)‖^2 ∂μ) atTop (𝓝 0) := by
  let R (n : ℕ) (x : X) := -Q n x
  let r (x : X) := -q x
  have hRM (n) : AEStronglyMeasurable (R n) μ := (hQM n).neg
  have hrM : AEStronglyMeasurable r μ := hqM.neg
  have hRI (n) : Integrable (fun x=>‖R n x‖^2) μ := by simpa only [R,norm_neg] using hQI n
  have hrI : Integrable (fun x=>‖r x‖^2) μ := by simpa only [r,norm_neg] using hqI
  have hR : Tendsto (fun n=>∫ x,‖R n x-r x‖^2 ∂μ) atTop (𝓝 0) := by
    simpa only [R,r,neg_sub_neg,norm_sub_rev] using hQ
  have hPD (n) := actual_L2_sq_sub_integrable μ (P n) p (hPM n) hpM (hPI n) hpI
  have hRD (n) := actual_L2_sq_sub_integrable μ (R n) r (hRM n) hrM (hRI n) hrI
  have hCD (n) := actual_L2_sq_sub_integrable μ (fun x=>P n x-R n x) (fun x=>p x-r x)
    ((hPM n).sub (hRM n)) (hpM.sub hrM)
    (actual_L2_sq_sub_integrable μ (P n) (R n) (hPM n) (hRM n) (hPI n) (hRI n))
    (actual_L2_sq_sub_integrable μ p r hpM hrM hpI hrI)
  simpa only [R,r,sub_neg_eq_add] using
    actual_L2_subtract_limits μ P R p r hPD hRD hCD hP hR

theorem actual_harriman_orbital_derivative_continuity
    {Y : Type*} [MeasurableSpace Y] (μ : Measure (ℝ×Y))
    (a : ℕ→ℝ→ℝ) (a0 : ℝ→ℝ) (m : ℕ→ℝ) (m0 c K : ℝ)
    (hc : 0<c) (hK : 0≤K) (hm : ∀ n,c≤m n) (hm0 : c≤m0) (hmT : Tendsto m atTop (𝓝 m0))
    (ha : ∀ n,Continuous (a n)) (ha0 : Continuous a0)
    (hA : ∀ n,Integrable (fun t=>(a n t)^2)) (hA0 : Integrable (fun t=>(a0 t)^2))
    (hCDF : ∀ t,Tendsto (fun n=>harrimanCDF (a n) (m n) t) atTop (𝓝 (harrimanCDF a0 m0 t)))
    (hRate : ∀ n t,|(a n t)^2/m n|≤K) (hRate0 : ∀ t,|(a0 t)^2/m0|≤K)
    (hRateT : ∀ t,Tendsto (fun n=>(a n t)^2/m n) atTop (𝓝 ((a0 t)^2/m0)))
    (f df : ℕ→ℝ×Y→ℝ) (f0 df0 : ℝ×Y→ℝ)
    (hfM : ∀ n,AEStronglyMeasurable (f n) μ) (hf0M : AEStronglyMeasurable f0 μ)
    (hdfM : ∀ n,AEStronglyMeasurable (df n) μ) (hdf0M : AEStronglyMeasurable df0 μ)
    (hfI : ∀ n,Integrable (fun x=>(f n x)^2) μ) (hf0I : Integrable (fun x=>(f0 x)^2) μ)
    (hdfI : ∀ n,Integrable (fun x=>(df n x)^2) μ) (hdf0I : Integrable (fun x=>(df0 x)^2) μ)
    (hD : ∀ n,Integrable (fun x=>(f n x-f0 x)^2) μ)
    (hDD : ∀ n,Integrable (fun x=>(df n x-df0 x)^2) μ)
    (hF : Tendsto (fun n=>∫ x,(f n x-f0 x)^2 ∂μ) atTop (𝓝 0))
    (hDF : Tendsto (fun n=>∫ x,(df n x-df0 x)^2 ∂μ) atTop (𝓝 0))
    (N : ℕ) (k : Fin N) (v : ℝ) :
    Tendsto (fun n=>∫ x,‖harrimanOrbitalDerivative (a n) (m n) N (f n) k x (df n x) v-
      harrimanOrbitalDerivative a0 m0 N f0 k x (df0 x) v‖^2 ∂μ) atTop (𝓝 0) := by
  let b : ℝ := (k:ℕ)-(N-1:ℝ)/2
  let g : ℝ := 2*Real.pi*b*v
  let B (n : ℕ) (x : ℝ×Y) := normalizedHarrimanPhase (a n) (m n) b x.1
  let B0 (x : ℝ×Y) := normalizedHarrimanPhase a0 m0 b x.1
  let R (n : ℕ) (x : ℝ×Y) : ℂ := ((a n x.1)^2/m n:ℝ)
  let R0 (x : ℝ×Y) : ℂ := ((a0 x.1)^2/m0:ℝ)
  let C (n : ℕ) (x : ℝ×Y) := B n x*Complex.I*(g:ℂ)*R n x
  let C0 (x : ℝ×Y) := B0 x*Complex.I*(g:ℂ)*R0 x
  let Kb := (Real.sqrt c)⁻¹
  let Kc := Kb * |g| * K
  have hKb : 0≤Kb := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hKc : 0≤Kc := by positivity
  have hB (n) (x : ℝ×Y) : ‖B n x‖≤Kb :=
    actual_normalized_harriman_phase_bound (a n) (m n) b x.1 c hc (hm n)
  have hB0 (x) : ‖B0 x‖≤Kb := actual_normalized_harriman_phase_bound a0 m0 b x.1 c hc hm0
  have hC (n : ℕ) (x : ℝ×Y) : ‖C n x‖≤Kc := by
    unfold C Kc
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul (mul_le_mul_of_nonneg_right (hB n x) (abs_nonneg _)) _ (norm_nonneg _) (by positivity)
    simpa only [R,Complex.norm_real,Real.norm_eq_abs] using hRate n x.1
  have hC0 (x) : ‖C0 x‖≤Kc := by
    unfold C0 Kc
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul (mul_le_mul_of_nonneg_right (hB0 x) (abs_nonneg _)) _ (norm_nonneg _) (by positivity)
    simpa only [R0,Complex.norm_real,Real.norm_eq_abs] using hRate0 x.1
  have hBM (n) : AEStronglyMeasurable (B n) μ :=
    (actual_harriman_normalized_phase_measurable (a n) (m n) b (ha n) (hA n)).aestronglyMeasurable
  have hB0M : AEStronglyMeasurable B0 μ :=
    (actual_harriman_normalized_phase_measurable a0 m0 b ha0 hA0).aestronglyMeasurable
  have hRM (n) : AEStronglyMeasurable (R n) μ :=
    (((((ha n).measurable.comp measurable_fst).pow_const 2).div_const (m n)).aestronglyMeasurable |> Complex.continuous_ofReal.comp_aestronglyMeasurable)
  have hR0M : AEStronglyMeasurable R0 μ :=
    ((((ha0.measurable.comp measurable_fst).pow_const 2).div_const m0).aestronglyMeasurable |> Complex.continuous_ofReal.comp_aestronglyMeasurable)
  have hCM (n) : AEStronglyMeasurable (C n) μ :=
    (((hBM n).mul aestronglyMeasurable_const).mul aestronglyMeasurable_const).mul (hRM n)
  have hC0M : AEStronglyMeasurable C0 μ :=
    ((hB0M.mul aestronglyMeasurable_const).mul aestronglyMeasurable_const).mul hR0M
  have hBL (x : ℝ×Y) : Tendsto (fun n=>B n x) atTop (𝓝 (B0 x)) :=
    actual_normalized_harriman_phase_limit a a0 m m0 b x.1 (hc.trans_le hm0) hmT (hCDF x.1)
  have hCL (x : ℝ×Y) : Tendsto (fun n=>C n x) atTop (𝓝 (C0 x)) :=
    ((((hBL x).mul (tendsto_const_nhds (x:=Complex.I))).mul (tendsto_const_nhds (x:=(g:ℂ)))).mul
      ((Complex.continuous_ofReal.tendsto _).comp (hRateT x.1)))
  have hFMC (n) : AEStronglyMeasurable (fun x=>(f n x:ℂ)) μ := Complex.continuous_ofReal.comp_aestronglyMeasurable (hfM n)
  have hF0MC : AEStronglyMeasurable (fun x=>(f0 x:ℂ)) μ := Complex.continuous_ofReal.comp_aestronglyMeasurable hf0M
  have hDFMC (n) : AEStronglyMeasurable (fun x=>(df n x:ℂ)) μ := Complex.continuous_ofReal.comp_aestronglyMeasurable (hdfM n)
  have hDF0MC : AEStronglyMeasurable (fun x=>(df0 x:ℂ)) μ := Complex.continuous_ofReal.comp_aestronglyMeasurable hdf0M
  have hFIC (n) : Integrable (fun x=>‖(f n x:ℂ)‖^2) μ := by simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using hfI n
  have hF0IC : Integrable (fun x=>‖(f0 x:ℂ)‖^2) μ := by simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using hf0I
  have hDFIC (n) : Integrable (fun x=>‖(df n x:ℂ)‖^2) μ := by simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using hdfI n
  have hDF0IC : Integrable (fun x=>‖(df0 x:ℂ)‖^2) μ := by simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using hdf0I
  have hDIC (n) : Integrable (fun x=>‖(f n x:ℂ)-(f0 x:ℂ)‖^2) μ := by
    simpa only [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hD n
  have hDDIC (n) : Integrable (fun x=>‖(df n x:ℂ)-(df0 x:ℂ)‖^2) μ := by
    simpa only [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hDD n
  have hFTC : Tendsto (fun n=>∫ x,‖(f n x:ℂ)-(f0 x:ℂ)‖^2 ∂μ) atTop (𝓝 0) := by
    simpa only [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hF
  have hDFTC : Tendsto (fun n=>∫ x,‖(df n x:ℂ)-(df0 x:ℂ)‖^2 ∂μ) atTop (𝓝 0) := by
    simpa only [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hDF
  have hP := actual_complex_multiplier_L2_continuity μ B B0 (fun n x=>(df n x:ℂ)) (fun x=>(df0 x:ℂ))
    Kb hKb hB hB0 hBM hB0M hDFMC hDF0MC hDF0IC hDDIC hDFTC (Filter.Eventually.of_forall hBL)
  have hQ := actual_complex_multiplier_L2_continuity μ C C0 (fun n x=>(f n x:ℂ)) (fun x=>(f0 x:ℂ))
    Kc hKc hC hC0 hCM hC0M hFMC hF0MC hF0IC hDIC hFTC (Filter.Eventually.of_forall hCL)
  have hPM (n) := (hBM n).mul (hDFMC n)
  have hpM := hB0M.mul hDF0MC
  have hQM (n) := (hCM n).mul (hFMC n)
  have hqM := hC0M.mul hF0MC
  have hPI (n) := actual_complex_bounded_product_integrable μ (B n) (fun x=>(df n x:ℂ)) Kb hKb (hB n) (hBM n) (hDFMC n) (hDFIC n)
  have hpI := actual_complex_bounded_product_integrable μ B0 (fun x=>(df0 x:ℂ)) Kb hKb hB0 hB0M hDF0MC hDF0IC
  have hQI (n) := actual_complex_bounded_product_integrable μ (C n) (fun x=>(f n x:ℂ)) Kc hKc (hC n) (hCM n) (hFMC n) (hFIC n)
  have hqI := actual_complex_bounded_product_integrable μ C0 (fun x=>(f0 x:ℂ)) Kc hKc hC0 hC0M hF0MC hF0IC
  have hS := actual_L2_addition_from_strong μ (fun n x=>B n x*(df n x:ℂ))
    (fun n x=>C n x*(f n x:ℂ)) (fun x=>B0 x*(df0 x:ℂ)) (fun x=>C0 x*(f0 x:ℂ))
    hPM hQM hpM hqM hPI hQI hpI hqI hP hQ
  have hEq (n x) : B n x*(df n x:ℂ)+C n x*(f n x:ℂ)=
      harrimanOrbitalDerivative (a n) (m n) N (f n) k x (df n x) v := by
    unfold C B R g b harrimanOrbitalDerivative
    simp_rw [actual_normalized_harriman_phase_formula]
    push_cast
    ring
  have hEq0 (x) : B0 x*(df0 x:ℂ)+C0 x*(f0 x:ℂ)=
      harrimanOrbitalDerivative a0 m0 N f0 k x (df0 x) v := by
    unfold C0 B0 R0 g b harrimanOrbitalDerivative
    simp_rw [actual_normalized_harriman_phase_formula]
    push_cast
    ring
  simpa only [hEq,hEq0] using hS

#print axioms actual_complex_bounded_product_integrable
#print axioms actual_L2_addition_from_strong
#print axioms actual_harriman_orbital_derivative_continuity
end
end LiebFiniteSpinSewing
