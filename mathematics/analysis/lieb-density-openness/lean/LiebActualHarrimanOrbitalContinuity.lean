import LiebActualComplexPhaseStrong

/-! Actual positive-mass Harriman phase and orbital continuity on the
underlying measure space. The two differentiated phase/amplitude terms
are treated with genuine strong L² convergence. A common positive mass
lower bound and common rate bound suffice; the preceding uniform CDF
and rate theorems supply these after ignoring finitely many terms. -/
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

def normalizedHarrimanPhase (a : ℝ→ℝ) (m b t : ℝ) : ℂ :=
  ((Real.sqrt m)⁻¹:ℝ) • harrimanPhase a m b t

theorem actual_normalized_harriman_phase_formula (a : ℝ→ℝ) (m b t : ℝ) :
    normalizedHarrimanPhase a m b t=(((Real.sqrt m)⁻¹:ℝ):ℂ)*harrimanPhase a m b t := by
  rw [normalizedHarrimanPhase,Complex.real_smul]

theorem actual_normalized_harriman_phase_bound
    (a : ℝ→ℝ) (m b t c : ℝ) (hc : 0<c) (hm : c≤m) :
    ‖normalizedHarrimanPhase a m b t‖≤(Real.sqrt c)⁻¹ := by
  have hm' : 0<m := hc.trans_le hm
  rw [normalizedHarrimanPhase,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  rw [show ‖harrimanPhase a m b t‖=1 by exact Complex.norm_exp_ofReal_mul_I _,mul_one]
  exact (inv_le_inv₀ (Real.sqrt_pos.mpr hm') (Real.sqrt_pos.mpr hc)).mpr (Real.sqrt_le_sqrt hm)

theorem actual_normalized_harriman_phase_limit
    (a : ℕ→ℝ→ℝ) (a0 : ℝ→ℝ) (m : ℕ→ℝ) (m0 b t : ℝ)
    (hm0 : 0<m0) (hmT : Tendsto m atTop (𝓝 m0))
    (hC : Tendsto (fun n=>harrimanCDF (a n) (m n) t) atTop (𝓝 (harrimanCDF a0 m0 t))) :
    Tendsto (fun n=>normalizedHarrimanPhase (a n) (m n) b t) atTop
      (𝓝 (normalizedHarrimanPhase a0 m0 b t)) := by
  have hS := (Real.continuous_sqrt.tendsto _).comp hmT
  have hInv : Tendsto (fun n=>(Real.sqrt (m n))⁻¹) atTop (𝓝 (Real.sqrt m0)⁻¹) :=
    hS.inv₀ (Real.sqrt_pos.mpr hm0).ne'
  have h1 := (tendsto_const_nhds (x:=2*Real.pi*b)).mul hC
  have h2 := (Complex.continuous_ofReal.tendsto _).comp h1
  have h3 := (Complex.continuous_exp.tendsto _).comp (h2.mul (tendsto_const_nhds (x:=Complex.I)))
  exact hInv.smul h3

theorem actual_harriman_normalized_phase_measurable {Y : Type*} [MeasurableSpace Y]
    (a : ℝ→ℝ) (m b : ℝ) (ha : Continuous a) (hI : Integrable (fun t=>(a t)^2)) :
    Measurable (fun x : ℝ×Y=>normalizedHarrimanPhase a m b x.1) := by
  have hC : Continuous (harrimanCDF a m) :=
    continuous_iff_continuousAt.mpr fun t=>(actual_harriman_CDF_derivative a m ha hI t).continuousAt
  have hPhase : Continuous (harrimanPhase a m b) := by
    unfold harrimanPhase
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul hC)).mul continuous_const)
  exact ((continuous_const.smul hPhase).measurable.comp measurable_fst)

theorem actual_harriman_orbital_value_continuity
    {Y : Type*} [MeasurableSpace Y] (μ : Measure (ℝ×Y))
    (a : ℕ→ℝ→ℝ) (a0 : ℝ→ℝ) (m : ℕ→ℝ) (m0 c : ℝ)
    (hc : 0<c) (hm : ∀ n,c≤m n) (hm0 : c≤m0) (hmT : Tendsto m atTop (𝓝 m0))
    (ha : ∀ n,Continuous (a n)) (ha0 : Continuous a0)
    (hA : ∀ n,Integrable (fun t=>(a n t)^2)) (hA0 : Integrable (fun t=>(a0 t)^2))
    (hCDF : ∀ t,Tendsto (fun n=>harrimanCDF (a n) (m n) t) atTop (𝓝 (harrimanCDF a0 m0 t)))
    (f : ℕ→ℝ×Y→ℝ) (f0 : ℝ×Y→ℝ)
    (hfM : ∀ n,AEStronglyMeasurable (f n) μ) (hf0M : AEStronglyMeasurable f0 μ)
    (hf0I : Integrable (fun x=>(f0 x)^2) μ)
    (hD : ∀ n,Integrable (fun x=>(f n x-f0 x)^2) μ)
    (hF : Tendsto (fun n=>∫ x,(f n x-f0 x)^2 ∂μ) atTop (𝓝 0))
    (N : ℕ) (k : Fin N) :
    Tendsto (fun n=>∫ x,‖harrimanOrbital (a n) (m n) N (f n) k x-
      harrimanOrbital a0 m0 N f0 k x‖^2 ∂μ) atTop (𝓝 0) := by
  let b : ℝ := (k:ℕ)-(N-1:ℝ)/2
  let B (n : ℕ) (x : ℝ×Y) := normalizedHarrimanPhase (a n) (m n) b x.1
  let B0 (x : ℝ×Y) := normalizedHarrimanPhase a0 m0 b x.1
  have hBound (n : ℕ) (x : ℝ×Y) := actual_normalized_harriman_phase_bound (a n) (m n) b x.1 c hc (hm n)
  have hBound0 (x : ℝ×Y) := actual_normalized_harriman_phase_bound a0 m0 b x.1 c hc hm0
  have hBM (n) : AEStronglyMeasurable (B n) μ :=
    (actual_harriman_normalized_phase_measurable (a n) (m n) b (ha n) (hA n)).aestronglyMeasurable
  have hB0M : AEStronglyMeasurable B0 μ :=
    (actual_harriman_normalized_phase_measurable a0 m0 b ha0 hA0).aestronglyMeasurable
  have hBL : ∀ᵐ x ∂μ,Tendsto (fun n=>B n x) atTop (𝓝 (B0 x)) :=
    Filter.Eventually.of_forall fun x=>actual_normalized_harriman_phase_limit a a0 m m0 b x.1 (hc.trans_le hm0) hmT (hCDF x.1)
  have hFM (n) : AEStronglyMeasurable (fun x=>(f n x:ℂ)) μ := Complex.continuous_ofReal.comp_aestronglyMeasurable (hfM n)
  have hF0M : AEStronglyMeasurable (fun x=>(f0 x:ℂ)) μ := Complex.continuous_ofReal.comp_aestronglyMeasurable hf0M
  have hF0I : Integrable (fun x=>‖(f0 x:ℂ)‖^2) μ := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using hf0I
  have hDI (n) : Integrable (fun x=>‖(f n x:ℂ)-(f0 x:ℂ)‖^2) μ := by
    simpa only [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hD n
  have hFT : Tendsto (fun n=>∫ x,‖(f n x:ℂ)-(f0 x:ℂ)‖^2 ∂μ) atTop (𝓝 0) := by
    simpa only [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hF
  have h := actual_complex_multiplier_L2_continuity μ B B0 (fun n x=>(f n x:ℂ))
    (fun x=>(f0 x:ℂ)) ((Real.sqrt c)⁻¹) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    hBound hBound0 hBM hB0M hFM hF0M hF0I hDI hFT hBL
  have he (n x) : B n x*(f n x:ℂ)=harrimanOrbital (a n) (m n) N (f n) k x := by
    unfold B
    rw [actual_normalized_harriman_phase_formula,harrimanOrbital]
    push_cast
    unfold b
    ring
  have he0 (x) : B0 x*(f0 x:ℂ)=harrimanOrbital a0 m0 N f0 k x := by
    unfold B0
    rw [actual_normalized_harriman_phase_formula,harrimanOrbital]
    push_cast
    unfold b
    ring
  simpa only [he,he0] using h

#print axioms actual_normalized_harriman_phase_formula
#print axioms actual_normalized_harriman_phase_bound
#print axioms actual_normalized_harriman_phase_limit
#print axioms actual_harriman_normalized_phase_measurable
#print axioms actual_harriman_orbital_value_continuity
end
end LiebFiniteSpinSewing
