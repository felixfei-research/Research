import LLLLandauPartial

namespace LLLCharge
noncomputable section
open Complex

def landauJx (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :=
  (star (f p) * magneticY p.1 (f p) (landauDy f p)).im
def landauJy (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :=
  (star (f p) * landauDx f p).im

theorem landauJx_c1 {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (landauJx f) := by
  have h : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  unfold landauJx magneticY
  have hc : ContDiff ℝ 1 (fun p : ℝ × ℝ => star (f p)) := Complex.conjCLE.contDiff.comp h
  have hx : ContDiff ℝ 1 (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  exact Complex.imCLM.contDiff.comp (hc.mul ((landau_partial_y_contDiff hf).add ((contDiff_const.mul hx).mul h)))

theorem landauJy_c1 {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (landauJy f) := by
  have h : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  unfold landauJy
  exact Complex.imCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp h).mul (landau_partial_x_contDiff hf))

theorem landauJx_derivative {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f) (x y : ℝ) :
    HasDerivAt (fun t => landauJx f (t,y))
      (star (landauDx f (x,y)) * magneticY x (f (x,y)) (landauDy f (x,y)) +
        star (f (x,y)) * (landauDx (landauDy f) (x,y) + I*f (x,y) +
          I*(x:ℂ)*landauDx f (x,y))).im x := by
  have hD : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hY : Differentiable ℝ (landauDy f) := (landau_partial_y_contDiff hf).differentiable (by norm_num)
  have hx := landau_partial_x (hD (x,y))
  have hyx := landau_partial_x (hY (x,y))
  have hi : HasDerivAt (fun t : ℝ => I*(t:ℂ)) I x := by
    simpa using ((hasDerivAt_id x).ofReal_comp.const_mul I)
  have h := hx.star.mul (hyx.add (hi.mul hx))
  convert Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h using 1
  simp [magneticY]
  ring

theorem landauJy_derivative {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f) (x y : ℝ) :
    HasDerivAt (fun t => landauJy f (x,t))
      (star (landauDy f (x,y)) * landauDx f (x,y) +
        star (f (x,y)) * landauDy (landauDx f) (x,y)).im y := by
  have hD : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hX : Differentiable ℝ (landauDx f) := (landau_partial_x_contDiff hf).differentiable (by norm_num)
  have hv := (landau_partial_y (hD (x,y))).star.mul (landau_partial_y (hX (x,y)))
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hv

theorem landau_actual_current_curl {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f) (x y : ℝ) :
    ‖landauFirst x (f (x,y)) (landauDx f (x,y)) (landauDy f (x,y))‖^2 =
      ‖landauDx f (x,y)‖^2 + ‖magneticY x (f (x,y)) (landauDy f (x,y))‖^2 -
      ‖f (x,y)‖^2 + deriv (fun t => landauJx f (t,y)) x -
      deriv (fun t => landauJy f (x,t)) y := by
  rw [(landauJx_derivative hf x y).deriv,(landauJy_derivative hf x y).deriv]
  rw [landau_square_jet x _ _ _ _ _ (landau_mixed_partial hf (x,y))]
  simp only [magneticCurrentDerivative, Complex.sub_im,Complex.add_im]
  ring

#print axioms landauJx_derivative
#print axioms landauJy_derivative
#print axioms landau_actual_current_curl
end
end LLLCharge
