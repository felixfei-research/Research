import MottTwoLevel
import Mathlib.MeasureTheory.Function.JacobianOneDim
open Set MeasureTheory
open scoped ENNReal
namespace MottCoefficient

noncomputable def radical (D τ : ℝ) := Real.sqrt (D^2-4*τ^2)

theorem radicand_pos {D τ : ℝ} (hD : 0<D) (hτ : τ∈Ioo 0 (D/2)) :
    0<D^2-4*τ^2 := by
  have hh := mul_pos (show 0<D-2*τ by linarith [hτ.2]) (show 0<D+2*τ by linarith [hτ.1])
  nlinarith

theorem radical_deriv {D τ : ℝ} (hD : 0<D) (hτ : τ∈Ioo 0 (D/2)) :
    HasDerivAt (radical D) (-4*τ/radical D τ) τ := by
  have h : HasDerivAt (fun t : ℝ=>D^2-4*t^2) (0-4*(2*τ)) τ :=
    by simpa [id] using (hasDerivAt_const τ (D^2)).sub (((hasDerivAt_id τ).pow 2).const_mul 4)
  convert h.sqrt (radicand_pos hD hτ).ne' using 1
  · unfold radical
    field_simp
    ring

theorem radical_image {D : ℝ} (hD : 0<D) :
    radical D '' Ioo 0 (D/2) = Ioo 0 D := by
  ext u
  constructor
  · rintro ⟨τ,hτ,rfl⟩
    have h := radicand_pos hD hτ
    have hs : 0<radical D τ := Real.sqrt_pos.mpr h
    have hsq : (radical D τ)^2=D^2-4*τ^2 := Real.sq_sqrt h.le
    exact ⟨hs,by nlinarith [sq_pos_of_pos hτ.1]⟩
  · intro hu
    let τ := Real.sqrt (D^2-u^2)/2
    have h : 0<D^2-u^2 := by nlinarith [hu.1,hu.2]
    have ht : 0<τ := div_pos (Real.sqrt_pos.mpr h) (by norm_num)
    have hh : 4*τ^2=D^2-u^2 := by
      dsimp [τ]
      rw [div_pow,Real.sq_sqrt h.le]
      ring
    have hτ : τ<D/2 := by nlinarith [sq_pos_of_pos hu.1]
    refine ⟨τ,⟨ht,hτ⟩,?_⟩
    unfold radical
    rw [show D^2-4*τ^2=u^2 by linarith,Real.sqrt_sq hu.1.le]

theorem radical_inj {D : ℝ} (hD : 0<D) :
    InjOn (radical D) (Ioo 0 (D/2)) := by
  intro s hs t ht h
  have h₁ : (radical D s)^2=D^2-4*s^2 := Real.sq_sqrt (radicand_pos hD hs).le
  have h₂ : (radical D t)^2=D^2-4*t^2 := Real.sq_sqrt (radicand_pos hD ht).le
  rw [h] at h₁
  exact (sq_eq_sq₀ hs.1.le ht.1.le).mp (by linarith)

theorem coarea_connector_density {D : ℝ} (hD : 0<D) :
    (∫⁻ τ in Ioo 0 (D/2), ENNReal.ofReal (2*τ*D/radical D τ)) = ENNReal.ofReal (D^2/2) := by
  let f := fun _ : ℝ=>ENNReal.ofReal (D/2)
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun τ hτ=>(radical_deriv hD hτ).hasDerivWithinAt) (radical_inj hD) f
  rw [radical_image hD] at h
  calc
    _ = ∫⁻ τ in Ioo 0 (D/2), ENNReal.ofReal (|-4*τ/radical D τ|)*f (radical D τ) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro τ hτ
      have hp : 0<radical D τ := Real.sqrt_pos.mpr (radicand_pos hD hτ)
      have hneg : -4*τ/radical D τ≤0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hτ.1]) hp.le
      change ENNReal.ofReal (2*τ*D/radical D τ) =
        ENNReal.ofReal (|-4*τ/radical D τ|)*ENNReal.ofReal (D/2)
      rw [abs_of_nonpos hneg,←ENNReal.ofReal_mul (neg_nonneg.mpr hneg)]
      congr 1
      ring
    _ = ∫⁻ τ in Ioo 0 D, f τ := h.symm
    _ = _ := by
      simp only [f,lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero]
      rw [←ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end MottCoefficient
