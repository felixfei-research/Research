import GWNoACHyperbolicGeometry
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

open scoped ENNReal
open Set MeasureTheory
noncomputable section
namespace GWNoAC

def hyperbolicDensity (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (z.im^2)⁻¹

def hyperbolicArea : Measure Upper :=
  Measure.comap Subtype.val (volume.withDensity hyperbolicDensity)

theorem area_apply (B : Set Upper) (hB : MeasurableSet B) :
    hyperbolicArea B = ∫⁻ z in Subtype.val '' B, hyperbolicDensity z ∂volume := by
  have hE := MeasurableEmbedding.subtype_coe upper_measurable
  rw [hyperbolicArea,Measure.comap_apply Subtype.val hE.injective
    (fun _ h=>hE.measurableSet_image.mpr h) _ hB, withDensity_apply _ (hE.measurableSet_image.mpr hB)]

theorem preserve_area_of_derivative
    (T : Upper ≃ᵐ Upper) (g : ℂ → ℂ) (dg : ℂ → ℂ →L[ℝ] ℂ)
    (hT : ∀ z : Upper,(T z).val=g z.val)
    (hDerivative : ∀ z ∈ upperDomain, HasFDerivAt g (dg z) z)
    (densityRule : ∀ z ∈ upperDomain, ENNReal.ofReal |(dg z).det| * hyperbolicDensity (g z)=hyperbolicDensity z) :
    MeasurePreserving T hyperbolicArea hyperbolicArea := by
  refine ⟨T.measurable, Measure.ext fun B hB => ?_⟩
  rw [Measure.map_apply T.measurable hB,area_apply _ (T.measurable hB),area_apply _ hB]
  let A : Set ℂ := Subtype.val '' (T ⁻¹' B)
  have hA : MeasurableSet A := (MeasurableEmbedding.subtype_coe upper_measurable).measurableSet_image.mpr (T.measurable hB)
  have hAupper : A⊆upperDomain := by rintro _ ⟨z,_,rfl⟩; exact z.property
  have hInj : InjOn g A := by
    rintro _ ⟨z,_,rfl⟩ _ ⟨w,_,rfl⟩ h
    rw [← hT, ← hT] at h
    exact congrArg Subtype.val (T.injective (Subtype.ext h))
  have hBim : g '' A = Subtype.val '' B := by
    ext w
    constructor
    · rintro ⟨v,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨T z,hz,hT z⟩
    · rintro ⟨z,hz,rfl⟩
      have he := T.apply_symm_apply z
      refine ⟨(T.symm z).val,⟨T.symm z,?_,rfl⟩,?_⟩
      · change T (T.symm z)∈B
        simpa only [he]
      · rw [←hT,he]
  rw [←hBim,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA
        (fun z hz => (hDerivative z (hAupper hz)).hasFDerivWithinAt) hInj]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hA] with z hz
  exact (densityRule z (hAupper hz)).symm

theorem shift_area (p : ℝ) : MeasurePreserving (shiftU p) hyperbolicArea hyperbolicArea := by
  apply preserve_area_of_derivative (shiftU p) (fun z=>z+(p:ℂ)) (fun _ => (1:ℂ→L[ℝ]ℂ))
  · intros; rfl
  · intro z _
    exact (hasFDerivAt_id z).add_const (p:ℂ)
  · intro z _
    change ENNReal.ofReal |(LinearMap.id : ℂ→ₗ[ℝ]ℂ).det| * hyperbolicDensity (z+(p:ℂ)) = hyperbolicDensity z
    simp [hyperbolicDensity]

def cmulFDeriv (v : ℂ) : ℂ →L[ℝ] ℂ :=
  ((1 : ℂ →L[ℂ] ℂ).smulRight v).restrictScalars ℝ

theorem cmul_real_det (v : ℂ) : (cmulFDeriv v).det = Complex.normSq v := by
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix Complex.basisOneI]
  have he : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (cmulFDeriv v).toLinearMap =
      !![v.re,-v.im;v.im,v.re] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply,cmulFDeriv,Complex.mul_re,Complex.mul_im]
  rw [he,Matrix.det_fin_two_of,Complex.normSq_apply]
  ring

theorem inv_area : MeasurePreserving invU hyperbolicArea hyperbolicArea := by
  apply preserve_area_of_derivative invU (fun z : ℂ => -z⁻¹) (fun z=>cmulFDeriv ((z^2)⁻¹))
  · intros; rfl
  · intro z hz
    have hz0 : z≠0 := upper_ne_zero ⟨z,hz⟩
    have hd : HasDerivAt (fun x : ℂ => -x⁻¹) (- (-(z^2)⁻¹)) z := HasDerivAt.fun_neg (hasDerivAt_inv hz0)
    rw [neg_neg] at hd
    exact hd.hasFDerivAt.restrictScalars ℝ
  · intro z hz
    have hzJ : 0 < z.im := hz
    have hNZ : z≠0 := upper_ne_zero ⟨z,hz⟩
    have hn : 0 < Complex.normSq z := Complex.normSq_pos.mpr hNZ
    rw [cmul_real_det,abs_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_inv,pow_two,
      Complex.normSq_mul,hyperbolicDensity,hyperbolicDensity,Complex.neg_im,Complex.inv_im,neg_div,neg_neg,
      ←ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hn.ne',hzJ.ne']

theorem lower_area (q : ℝ) : MeasurePreserving (lowerU q) hyperbolicArea hyperbolicArea :=
  inv_area.comp ((shift_area q).comp inv_area)

#print axioms shift_area
#print axioms lower_area
end GWNoAC
