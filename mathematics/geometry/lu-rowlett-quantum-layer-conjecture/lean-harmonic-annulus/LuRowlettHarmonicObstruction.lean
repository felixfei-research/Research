import LuRowlettActualAnnulus
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

open Set Complex
open scoped BigOperators Interval
namespace LuRowlettActual

noncomputable def complexGradient (Y : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderiv ℝ Y z 1 : ℂ) - I * (fderiv ℝ Y z I : ℂ)

theorem complexGradient_re (Y : ℂ → ℝ) (z : ℂ) :
    (complexGradient Y z).re = fderiv ℝ Y z 1 := by
  simp [complexGradient, Complex.sub_re, Complex.mul_re]

theorem complexGradient_im (Y : ℂ → ℝ) (z : ℂ) :
    (complexGradient Y z).im = -fderiv ℝ Y z I := by
  simp [complexGradient, Complex.sub_im, Complex.mul_im]

theorem real_derivative_as_complexGradient (Y : ℂ → ℝ) (z v : ℂ) :
    fderiv ℝ Y z v = (complexGradient Y z * v).re := by
  have hv : v = v.re • (1 : ℂ) + v.im • I := by
    apply Complex.ext <;> simp
  calc
    _ = fderiv ℝ Y z (v.re • (1 : ℂ) + v.im • I) :=
      congrArg (fderiv ℝ Y z) hv
    _ = v.re * fderiv ℝ Y z 1 + v.im * fderiv ℝ Y z I := by
      rw [map_add, map_smul, map_smul]
      rfl
    _ = _ := by rw [Complex.mul_re, complexGradient_re, complexGradient_im]; ring

theorem vector_power_lift (f : Fin 3 → ℂ → ℂ) (γ : ℝ)
    (hf : ∀ i, DifferentiableOn ℂ (f i) annulus)
    (hn : ∀ z ∈ annulus, ∑ i, ‖f i z‖ ^ 2 = 2 * (‖z‖ ^ γ) ^ 2) :
    ∃ c : Fin 3 → ℂ, (∑ i, ‖c i‖ ^ 2) = 2 ∧
      ∀ i z, z ∈ logStrip → f i (Complex.exp z) = c i * Complex.exp ((γ : ℂ) * z) := by
  let q : ℂ → EuclideanSpace ℂ (Fin 3) := fun z => (EuclideanSpace.equiv (Fin 3) ℂ).symm
    (fun i => f i (Complex.exp z) / Complex.exp ((γ : ℂ) * z))
  have hcv : Convex ℝ logStrip :=
    (convex_Ioo (0 : ℝ) (Real.log 2)).linear_preimage Complex.reCLM.toLinearMap
  have ho : IsOpen logStrip := isOpen_Ioo.preimage Complex.reCLM.continuous
  have hdiff : DifferentiableOn ℂ q logStrip := by
    apply (EuclideanSpace.equiv (Fin 3) ℂ).symm.differentiable.comp_differentiableOn
    apply differentiableOn_pi.2
    intro i
    apply DifferentiableOn.div
    · exact (hf i).comp Complex.differentiable_exp.differentiableOn
        (fun z hz => exp_mem_annulus hz)
    · exact (Complex.differentiable_exp.comp
        ((differentiable_const (c := (γ : ℂ))).mul differentiable_id)).differentiableOn
    · exact fun z _ => Complex.exp_ne_zero _
  have hnq (z : ℂ) (hz : z ∈ logStrip) : ‖q z‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ i : Fin 3, ‖f i (Complex.exp z) / Complex.exp ((γ : ℂ) * z)‖ ^ 2) = 2
    simp_rw [norm_div, div_pow]
    rw [← Finset.sum_div, hn _ (exp_mem_annulus hz)]
    rw [Complex.norm_exp, ← Real.exp_mul, Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm z.re]
    field_simp [Real.exp_ne_zero _]
  let z₀ := liftPoint 0
  have hz₀ : z₀ ∈ logStrip := liftPoint_mem 0
  have hm : IsMaxOn (norm ∘ q) logStrip z₀ := by
    intro z hz
    change ‖q z‖ ≤ ‖q z₀‖
    have hs : ‖q z‖ ^ 2 = ‖q z₀‖ ^ 2 := (hnq z hz).trans (hnq z₀ hz₀).symm
    exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs)
  have he := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hcv.isPreconnected ho hdiff hz₀ hm
  refine ⟨fun i => q z₀ i, ?_, ?_⟩
  · rw [← EuclideanSpace.norm_sq_eq, hnq z₀ hz₀]
  · intro i z hz
    have hi := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v i) (he hz)
    change f i (Complex.exp z) / Complex.exp ((γ : ℂ) * z) = q z₀ i at hi
    exact (div_eq_iff (Complex.exp_ne_zero _)).mp hi

theorem harmonic_gradient_annular_obstruction (Y : Fin 3 → ℂ → ℝ) (γ : ℝ)
    (hlo : -2 < γ) (hhi : γ ≤ -1)
    (hY : ∀ i, DifferentiableOn ℝ (Y i) annulus)
    (hf : ∀ i, DifferentiableOn ℂ (complexGradient (Y i)) annulus)
    (hn : ∀ z ∈ annulus, ∑ i, ‖complexGradient (Y i) z‖ ^ 2 = 2 * (‖z‖ ^ γ) ^ 2)
    (hnull : ∀ z ∈ annulus, ∑ i, complexGradient (Y i) z ^ 2 = 0) : False := by
  obtain ⟨c, hc, hf⟩ := vector_power_lift (fun i => complexGradient (Y i)) γ hf hn
  have hcn : ∃ i, c i ≠ 0 := by
    by_contra! hz
    simp [hz] at hc
  obtain ⟨j, hj⟩ := hcn
  have hend : Complex.exp (liftPoint (2 * Real.pi)) = Complex.exp (liftPoint 0) := by
    unfold liftPoint
    push_cast
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I]
    simp
  have he := hf j (liftPoint (2 * Real.pi)) (liftPoint_mem _)
  have h0 := hf j (liftPoint 0) (liftPoint_mem _)
  rw [hend, h0] at he
  have hperiod : Complex.exp ((γ : ℂ) * (2 * (Real.pi : ℂ) * I)) = 1 := by
    unfold liftPoint at he
    push_cast at he
    simp only [zero_mul, add_zero] at he
    rw [mul_add, Complex.exp_add, ← mul_assoc] at he
    have hz := mul_ne_zero hj (Complex.exp_ne_zero ((γ : ℂ) * ((Real.log 2 / 2 : ℝ) : ℂ)))
    apply mul_left_cancel₀ hz
    simpa using he.symm
  obtain ⟨n, hn'⟩ := Complex.exp_eq_one_iff.mp hperiod
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hgn : γ = (n : ℝ) := by
    apply Complex.ofReal_injective
    push_cast
    exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) hp) I_ne_zero) hn'
  have hg : γ = -1 := by
    rw [hgn] at hlo hhi ⊢
    have hl : (-2 : ℤ) < n := by exact_mod_cast hlo
    have hh : n ≤ (-1 : ℤ) := by exact_mod_cast hhi
    have hn : n = -1 := by omega
    simp [hn]
  have hcim (i : Fin 3) : (c i).im = 0 := by
    let P : ℝ → ℝ := fun t => Y i (Complex.exp (liftPoint t))
    have hP : P (2 * Real.pi) = P 0 := by simp only [P, hend]
    have hd (t : ℝ) (_ : t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi)) :
        HasDerivAt P (-(c i).im) t := by
      let Z : ℂ → ℂ := fun w => ((Real.log 2 / 2 : ℝ) : ℂ) + w * I
      have hZ : HasDerivAt Z I (t : ℂ) := by
        simpa [Z] using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add
          ((Real.log 2 / 2 : ℝ) : ℂ)
      have hE : HasDerivAt (fun t : ℝ => Complex.exp (liftPoint t)) (Complex.exp (liftPoint t) * I) t := hZ.cexp.comp_ofReal
      have hY' : DifferentiableAt ℝ (Y i) (Complex.exp (liftPoint t)) :=
        (hY i).differentiableAt (open_annulus.mem_nhds (exp_mem_annulus (liftPoint_mem t)))
      have hC : HasDerivAt P (fderiv ℝ (Y i) (Complex.exp (liftPoint t))
          (Complex.exp (liftPoint t) * I)) t :=
        HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (f := fun t : ℝ => Complex.exp (liftPoint t))
          (l := Y i) t hY'.hasFDerivAt hE
      change HasDerivAt P (fderiv ℝ (Y i) (Complex.exp (liftPoint t))
        (Complex.exp (liftPoint t) * I)) t at hC
      rw [real_derivative_as_complexGradient, hf i _ (liftPoint_mem t), hg] at hC
      push_cast at hC
      have hprod : c i * Complex.exp ((-1 : ℂ) * liftPoint t) *
          (Complex.exp (liftPoint t) * I) = I * c i := by
        rw [neg_one_mul, Complex.exp_neg]
        field_simp [Complex.exp_ne_zero (liftPoint t)]
      simpa only [hprod, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] using hC
    have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
    rw [hP, sub_self, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hInt
    exact neg_eq_zero.mp ((mul_eq_zero.mp hInt).resolve_left (by positivity))
  have hz := hnull (Complex.exp (liftPoint 0)) (exp_mem_annulus (liftPoint_mem 0))
  simp_rw [hf _ _ (liftPoint_mem 0), mul_pow] at hz
  rw [← Finset.sum_mul] at hz
  have hsum : (∑ i, (c i) ^ 2) = 0 :=
    (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ (Complex.exp_ne_zero _))
  have hs := congrArg Complex.re hsum
  rw [Complex.re_sum] at hs
  simp only [pow_two, Complex.mul_re, hcim, zero_mul, sub_zero, Complex.zero_re] at hs
  simp only [Complex.sq_norm, Complex.normSq_apply, hcim, zero_mul, add_zero] at hc
  linarith

theorem complexGradient_holomorphic_of_harmonic (Y : ℂ → ℝ)
    (hY : ContDiffOn ℝ 2 Y annulus)
    (hLap : ∀ z ∈ annulus,
      fderiv ℝ (fderiv ℝ Y) z 1 1 + fderiv ℝ (fderiv ℝ Y) z I I = 0) :
    DifferentiableOn ℂ (complexGradient Y) annulus := by
  intro z hz
  have hC : ContDiffAt ℝ 2 Y z := hY.contDiffAt (open_annulus.mem_nhds hz)
  have hD : DifferentiableAt ℝ (fderiv ℝ Y) z :=
    (hC.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hS := hC.isSymmSndFDerivAt (by norm_num [minSmoothness])
  let D := fderiv ℝ (fderiv ℝ Y) z
  have hx : HasFDerivAt (fun z => fderiv ℝ Y z 1) (D.flip 1) z := by
    simpa [D] using hD.hasFDerivAt.clm_apply (hasFDerivAt_const (x := z) (c := (1 : ℂ)))
  have hy : HasFDerivAt (fun z => fderiv ℝ Y z I) (D.flip I) z := by
    simpa [D] using hD.hasFDerivAt.clm_apply (hasFDerivAt_const (x := z) (c := I))
  have hx' := Complex.ofRealCLM.hasFDerivAt.comp z hx
  have hy' := Complex.ofRealCLM.hasFDerivAt.comp z hy
  have hA : HasFDerivAt (complexGradient Y)
      (Complex.ofRealCLM.comp (D.flip 1) - I • Complex.ofRealCLM.comp (D.flip I)) z := by
    simpa only [complexGradient, smul_eq_mul, Function.comp_def, Complex.ofRealCLM_apply]
      using hx'.sub (hy'.const_smul I)
  have hCR : fderiv ℝ (complexGradient Y) z I = I • fderiv ℝ (complexGradient Y) z 1 := by
    rw [hA.fderiv]
    have hmix : D I 1 = D 1 I := hS I 1
    have hdiag : D 1 1 + D I I = 0 := hLap z hz
    apply Complex.ext
    · simp [D, smul_eq_mul, Complex.mul_re, Complex.sub_re, Complex.mul_im, Complex.sub_im]
      dsimp [D] at hmix
      linarith
    · simp [D, smul_eq_mul, Complex.mul_re, Complex.sub_re, Complex.mul_im, Complex.sub_im]
      dsimp [D] at hdiag
      linarith
  exact (complexOfReal_hasDerivAt hA.differentiableAt hCR).differentiableAt.differentiableWithinAt

/-- No actual C² harmonic conformal map into real three-space can have the
conical metric of the annular limit in the manuscript, without first
assuming planarity, orientation or a holomorphic coordinate representation. -/
theorem actual_harmonic_conformal_annulus_obstruction (Y : Fin 3 → ℂ → ℝ) (γ : ℝ)
    (hlo : -2 < γ) (hhi : γ ≤ -1)
    (hY : ∀ i, ContDiffOn ℝ 2 (Y i) annulus)
    (hLap : ∀ i z, z ∈ annulus →
      fderiv ℝ (fderiv ℝ (Y i)) z 1 1 + fderiv ℝ (fderiv ℝ (Y i)) z I I = 0)
    (hx : ∀ z ∈ annulus, (∑ i, (fderiv ℝ (Y i) z 1)^2) = (‖z‖ ^ γ)^2)
    (hy : ∀ z ∈ annulus, (∑ i, (fderiv ℝ (Y i) z I)^2) = (‖z‖ ^ γ)^2)
    (hxy : ∀ z ∈ annulus, (∑ i, fderiv ℝ (Y i) z 1 * fderiv ℝ (Y i) z I) = 0) :
    False := by
  apply harmonic_gradient_annular_obstruction Y γ hlo hhi
  · exact fun i => (hY i).differentiableOn (by norm_num)
  · exact fun i => complexGradient_holomorphic_of_harmonic (Y i) (hY i) (hLap i)
  · intro z hz
    simp_rw [Complex.sq_norm, Complex.normSq_apply, complexGradient_re, complexGradient_im, neg_mul_neg]
    rw [Finset.sum_add_distrib, ← Finset.sum_congr rfl (fun i _ => pow_two (fderiv ℝ (Y i) z 1)),
      ← Finset.sum_congr rfl (fun i _ => pow_two (fderiv ℝ (Y i) z I)), hx z hz, hy z hz]
    ring
  · intro z hz
    apply Complex.ext
    · rw [Complex.re_sum]
      simp_rw [pow_two, Complex.mul_re, complexGradient_re, complexGradient_im, neg_mul_neg]
      rw [Finset.sum_sub_distrib, ← Finset.sum_congr rfl (fun i _ => pow_two (fderiv ℝ (Y i) z 1)),
        ← Finset.sum_congr rfl (fun i _ => pow_two (fderiv ℝ (Y i) z I)), hx z hz, hy z hz]
      simp
    · rw [Complex.im_sum]
      simp_rw [pow_two, Complex.mul_im, complexGradient_re, complexGradient_im]
      calc
        _ = ∑ i, (-2 : ℝ) * (fderiv ℝ (Y i) z 1 * fderiv ℝ (Y i) z I) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [← Finset.mul_sum, hxy z hz]; simp

end LuRowlettActual

#print axioms LuRowlettActual.real_derivative_as_complexGradient
#print axioms LuRowlettActual.vector_power_lift
#print axioms LuRowlettActual.harmonic_gradient_annular_obstruction

#print axioms LuRowlettActual.complexGradient_holomorphic_of_harmonic
#print axioms LuRowlettActual.actual_harmonic_conformal_annulus_obstruction
