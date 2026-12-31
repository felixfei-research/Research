import LLLLandauFourierSmooth

namespace LLLCharge
noncomputable section
open MeasureTheory Complex Set

theorem landau_coeff_dy {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    {L a : ℝ} (hL : 0≤L) (hdual : a*L=2*Real.pi) (ht : landauTwisted L f)
    (k : ℤ) (x : ℝ) :
    landauCoeff L a k (landauDy f) x =
      -(I*((k:ℝ)*a:ℝ))*landauCoeff L a k f x := by
  let U : ℝ → ℂ := fun y => landauCharacter a k y*f (x,y)
  let V : ℝ → ℂ := fun y => I*((k:ℝ)*a:ℝ)*landauCharacter a k y*f (x,y)+landauCharacter a k y*landauDy f (x,y)
  have hF : Continuous (fun y : ℝ => f (x,y)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hDy : Continuous (fun y : ℝ => landauDy f (x,y)) :=
    (landau_partial_y_contDiff hf).continuous.comp (continuous_const.prodMk continuous_id)
  have hchar := landau_character_cont a k
  have hV : Continuous V := ((continuous_const.mul hchar).mul hF).add (hchar.mul hDy)
  have hd (y : ℝ) : HasDerivAt U (V y) y :=
    (landau_character_deriv a k y).mul (landau_partial_y (hf.differentiable (by norm_num) (x,y)))
  have E := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (hV.intervalIntegrable 0 L)
  have hb : U L=U 0 := by
    unfold U
    rw [landau_character_endpoint hdual]
    simpa using congrArg (fun t=>landauCharacter a k 0*t) (ht.2 x 0)
  rw [hb,sub_self,intervalIntegral.integral_of_le hL] at E
  change (∫ y, V y ∂landauLineMeasure L)=0 at E
  have A : Integrable (fun y=>landauCharacter a k y*f (x,y)) (landauLineMeasure L) :=
    (hchar.mul hF).integrableOn_Ioc
  have B : Integrable (fun y=>landauCharacter a k y*landauDy f (x,y)) (landauLineMeasure L) :=
    (hchar.mul hDy).integrableOn_Ioc
  have K : (∫ y, V y ∂landauLineMeasure L) =
    (I*((k:ℝ)*a:ℝ))*landauCoeff L a k f x + landauCoeff L a k (landauDy f) x := by
    unfold landauCoeff
    have H := integral_add (A.const_mul (I*((k:ℝ)*a:ℝ))) B
    rw [integral_const_mul] at H
    simp only [← mul_assoc] at H
    simpa only [V] using H
  rw [K] at E
  linear_combination E

theorem landau_coeff_magneticY {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    {L a : ℝ} (hL : 0≤L) (hdual : a*L=2*Real.pi) (ht : landauTwisted L f)
    (k : ℤ) (x : ℝ) :
    landauCoeff L a k (landauMagY f) x =
      I*((x-(k:ℝ)*a:ℝ):ℂ)*landauCoeff L a k f x := by
  have hF := hf.continuous.comp (continuous_const.prodMk continuous_id : Continuous (fun y : ℝ => (x,y)))
  have hDy := (landau_partial_y_contDiff hf).continuous.comp (continuous_const.prodMk continuous_id : Continuous (fun y : ℝ => (x,y)))
  have hchar := landau_character_cont a k
  have A : Integrable (fun y=>landauCharacter a k y*f (x,y)) (landauLineMeasure L) :=
    (hchar.mul hF).integrableOn_Ioc
  have B : Integrable (fun y=>landauCharacter a k y*landauDy f (x,y)) (landauLineMeasure L) :=
    (hchar.mul hDy).integrableOn_Ioc
  have E : (fun y => landauCharacter a k y * landauMagY f (x,y)) =
      fun y=>landauCharacter a k y*landauDy f (x,y)+(I*(x:ℂ))*(landauCharacter a k y*f (x,y)) := by
    funext y; simp [landauMagY,magneticY]; ring
  unfold landauCoeff at *
  rw [E,integral_add B (A.const_mul (I*(x:ℂ))),integral_const_mul]
  have H := landau_coeff_dy hf hL hdual ht k x
  unfold landauCoeff at H
  rw [H]
  push_cast
  ring

theorem landau_coeff_residual {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    {L a : ℝ} (hL : 0≤L) (hdual : a*L=2*Real.pi) (ht : landauTwisted L f)
    (k : ℤ) (x : ℝ) :
    deriv (landauCoeff L a k f) x + ((x-(k:ℝ)*a:ℝ):ℂ)*landauCoeff L a k f x =
      landauCoeff L a k (fun p=>landauFirst p.1 (f p) (landauDx f p) (landauDy f p)) x := by
  have hDx := (landau_partial_x_contDiff hf).continuous.comp (continuous_const.prodMk continuous_id : Continuous (fun y : ℝ => (x,y)))
  have hDy := (landau_magY_cont hf).comp (continuous_const.prodMk continuous_id : Continuous (fun y : ℝ => (x,y)))
  have hchar := landau_character_cont a k
  have A : Integrable (fun y=>landauCharacter a k y*landauDx f (x,y)) (landauLineMeasure L) :=
    (hchar.mul hDx).integrableOn_Ioc
  have B : Integrable (fun y=>landauCharacter a k y*landauMagY f (x,y)) (landauLineMeasure L) :=
    (hchar.mul hDy).integrableOn_Ioc
  rw [(landau_coeff_dx hf L a k x).deriv]
  have E : (fun y=>landauCharacter a k y*landauFirst x (f (x,y)) (landauDx f (x,y)) (landauDy f (x,y))) =
      fun y=>landauCharacter a k y*landauDx f (x,y)-I*(landauCharacter a k y*landauMagY f (x,y)) := by
    funext y; simp [landauFirst,landauMagY]; ring
  unfold landauCoeff
  rw [E,integral_sub A (B.const_mul I),integral_const_mul]
  have H := landau_coeff_magneticY hf hL hdual ht k x
  unfold landauCoeff at H
  rw [H]
  ring_nf
  rw [I_sq]
  ring

#print axioms landau_coeff_dy
#print axioms landau_coeff_residual
end
end LLLCharge
