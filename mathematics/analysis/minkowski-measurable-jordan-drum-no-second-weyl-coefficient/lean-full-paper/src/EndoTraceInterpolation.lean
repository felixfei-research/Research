import EndoActualRectangleTrace
open Set MeasureTheory
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1000000

theorem endo_rect_young {a b ε : ℝ} (hε : 0<ε)
    (f df : ℝ×ℝ→ℝ) (hc : Continuous f) (hdc : Continuous df) :
    2*(∫ z,|f z*df z| ∂endoRectVolume a b) ≤
     ε⁻¹*(∫ z,(f z)^2 ∂endoRectVolume a b)+ε*(∫ z,(df z)^2 ∂endoRectVolume a b) := by
  have H : ∀ z, 2*|f z*df z| ≤ ε⁻¹*(f z)^2+ε*(df z)^2 := by
    intro z
    rw [abs_mul]
    apply (le_of_mul_le_mul_left (a := ε) ?_ hε) 
    have h : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    have hh := sq_nonneg (|f z|-ε*|df z|)
    rw [mul_add, ←mul_assoc ε ε⁻¹, h, one_mul]
    rw [←sq_abs (f z), ←sq_abs (df z)]
    nlinarith only [hh]
  have Hi : Integrable (fun z => 2*|f z*df z|) (endoRectVolume a b) :=
    endo_rect_cont_integrable (continuous_const.mul (hc.mul hdc).abs)
  have Hf : Integrable (fun z => ε⁻¹*(f z)^2) (endoRectVolume a b) :=
    endo_rect_cont_integrable (continuous_const.mul (hc.pow 2))
  have Hd : Integrable (fun z => ε*(df z)^2) (endoRectVolume a b) :=
    endo_rect_cont_integrable (continuous_const.mul (hdc.pow 2))
  have M := integral_mono Hi (Hf.add Hd) H
  change (∫ z, 2*|f z*df z| ∂endoRectVolume a b) ≤ (∫ z, ε⁻¹*(f z)^2 + ε*(df z)^2 ∂endoRectVolume a b) at M
  rw [integral_const_mul, integral_add Hf Hd, integral_const_mul, integral_const_mul] at M
  exact M

theorem endo_rect_trace_vertical_interpolated {a b ε : ℝ} (ha : 0<a) (hb : 0<b) (hε : 0<ε)
    (f df : ℝ×ℝ→ℝ) (hc : Continuous f) (hdc : Continuous df)
    (hd : ∀ x y, HasDerivAt (fun t => f (t,y)) (df (x,y)) x)
    (e : ℝ) (he : e=0 ∨ e=a) :
    (∫ y in Icc (0:ℝ) b,(f (e,y))^2) ≤
      (a⁻¹+ε⁻¹)*(∫ z,(f z)^2 ∂endoRectVolume a b) +
       ε*(∫ z,(df z)^2 ∂endoRectVolume a b) := by
  have H := endo_rect_trace_vertical ha hb f df hc hdc hd e he
  have Y := endo_rect_young (a:=a) (b:=b) hε f df hc hdc
  apply le_of_mul_le_mul_left (a:=a) _ ha
  have hinv : a*a⁻¹=1 := mul_inv_cancel₀ ha.ne'
  calc
   a*(∫ y in Icc (0:ℝ) b,(f (e,y))^2) ≤
      (∫ z,(f z)^2 ∂endoRectVolume a b) + a*(2*(∫ z,|f z*df z| ∂endoRectVolume a b)) := by convert H using 1 <;> ring
   _ ≤ (∫ z,(f z)^2 ∂endoRectVolume a b) +
        a*(ε⁻¹*(∫ z,(f z)^2 ∂endoRectVolume a b)+ε*(∫ z,(df z)^2 ∂endoRectVolume a b)) :=
      add_le_add_left (mul_le_mul_of_nonneg_left Y ha.le) _
   _ = a*((a⁻¹+ε⁻¹)*(∫ z,(f z)^2 ∂endoRectVolume a b)+ε*(∫ z,(df z)^2 ∂endoRectVolume a b)) := by
      rw [show a*((a⁻¹+ε⁻¹)*(∫ z,(f z)^2 ∂endoRectVolume a b)+ε*(∫ z,(df z)^2 ∂endoRectVolume a b)) = (a*a⁻¹)*(∫ z,(f z)^2 ∂endoRectVolume a b)+a*(ε⁻¹*(∫ z,(f z)^2 ∂endoRectVolume a b)+ε*(∫ z,(df z)^2 ∂endoRectVolume a b)) by ring, hinv, one_mul]
#print axioms endo_rect_young
#print axioms endo_rect_trace_vertical_interpolated
end EndoConnected
