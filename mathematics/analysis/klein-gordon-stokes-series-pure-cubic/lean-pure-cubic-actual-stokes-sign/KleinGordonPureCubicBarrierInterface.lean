import KleinGordonPureCubicFiniteBase
import KleinGordonPureCubicStokesTelescoping

open Finset Filter
open scoped BigOperators
namespace KGActual
set_option maxHeartbeats 2500000

/-- Exact coefficient from the actual finite cubic remainder, not a
numerically interpolated base case. -/
theorem cubic_R2_one : sineCoordinate (cubicRemainder 2) 1=1/24 := by
  rw [cubic_remainder_two,cubicW_zero,cubic_W1_exact]
  norm_num [sineCoordinate,cubicSine,scalarFourier,pow_two,add_mul,mul_add,
    AddMonoidAlgebra.single_mul_single,Complex.mul_re,Complex.mul_im,
    Complex.div_re,Complex.div_im,Complex.inv_re,Complex.inv_im]

theorem cubic_R2_three : sineCoordinate (cubicRemainder 2) 3= -13/648 := by
  rw [cubic_remainder_two,cubicW_zero,cubic_W1_exact]
  norm_num [sineCoordinate,cubicSine,scalarFourier,pow_two,add_mul,mul_add,
    AddMonoidAlgebra.single_mul_single,Complex.mul_re,Complex.mul_im,
    Complex.div_re,Complex.div_im,Complex.inv_re,Complex.inv_im]

theorem cubic_C2 : cubicC 2= -1/81 := by
  have he := cubic_central_exact 2 (by norm_num)
  rw [cubic_X2,cubic_R2_one] at he
  norm_num [KGStokes.E] at he
  linarith

theorem cubic_W2_five : sineCoordinate (cubicW 2) 5=1/54 := by
  have h : cubicHigh (cubicW 2) 5=cubicW 2 5 := by rw [cubicHigh_apply];norm_num
  rw [cubicHigh_W2_exact,scalarFourier_apply_mul,cubicSine_apply_pos 5 (by norm_num)] at h
  unfold sineCoordinate
  rw [←h]
  norm_num [Complex.mul_re,Complex.mul_im,Complex.inv_re,Complex.inv_im]

theorem cubic_X3 : cubicX 3=1303/7290 := by
  have h := cubic_third_exact 2 (by norm_num)
  rw [cubic_X2,cubic_C2,cubic_W2_five,cubic_R2_three] at h
  norm_num [KGStokes.D] at h
  linarith

theorem cubic_R2_small : cubicR 2≤8/81 := by
  have h1 := cubicW_norm_bound 1
  rw [KGStokes.vol,cubic_X1,cubic_C1,cubic_G1] at h1
  norm_num at h1
  unfold cubicR
  rw [cubic_remainder_two,pow_two,←mul_assoc]
  have h0 := fourierL1_scalar_mul_le (1/2:ℂ) (cubicW 0)
  rw [cubicW0_norm,mul_one,show ‖(1/2:ℂ)‖=1/2 by norm_num [norm_div]] at h0
  refine (fourierL1_mul_le _ _).trans
    (mul_le_mul ((fourierL1_mul_le _ _).trans (mul_le_mul h0 h1 (fourierL1_nonneg _) (by norm_num))) h1
      (fourierL1_nonneg _) (by positivity)) |>.trans_eq ?_
  norm_num

theorem cubic_G3_small : cubicG 3≤334/21870 := by
  have h := cubic_high_bound 2 (by norm_num)
  rw [cubic_G2,cubic_X2] at h
  norm_num [KGStokes.D] at h
  linarith [cubic_R2_small]

theorem cubic_R3_small : cubicR 3≤1/10 := by
  have h := cubic_R_envelope 3
  have hI : Finset.Ico 1 3={1,2} := by decide
  have hI2 : Finset.Ico 1 2={1} := by decide
  have hI1 : Finset.Ico 1 1=∅ := by decide
  norm_num [KGStokes.envelope,hI,hI2,hI1,KGStokes.vol,cubic_X1,cubic_C1,cubic_G1,cubic_X2,cubic_C2,cubic_G2,
    KGStokes.w,Nat.choose,Finset.sum_insert] at h
  linarith

theorem cubic_C3_small : |cubicC 3|≤(2/5+4/15)/50 := by
  have h := cubic_central_bound 3 (by norm_num)
  rw [cubic_X3] at h
  norm_num [KGStokes.E] at h
  linarith [cubic_R3_small]

/-- The old quantitative barrier's entire abstract recurrence is now
instantiated from the actual formal Borel coefficient sequence.
Every finite base value and every recurrence inequality is proved. -/
theorem actual_cubic_wiener_recurrence : KGStokes.WienerRecurrence cubicX cubicC cubicG cubicR := by
  refine ⟨(fun _=>fourierL1_nonneg _),(fun _=>fourierL1_nonneg _),cubic_X1,cubic_C1,cubic_G1,
    cubic_X2,cubic_C2,cubic_G2,cubic_X3,cubic_C3_small,cubic_G3_small,(fun k hk=>cubic_R_envelope k),?_,?_,?_⟩
  · intro k hk
    obtain ⟨m,rfl⟩ : ∃ m:ℕ,k=m+1 := ⟨k-1,by omega⟩
    have h := cubic_third_bound m (by omega)
    simpa only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] using h
  · intro k hk
    obtain ⟨m,rfl⟩ : ∃ m:ℕ,k=m+1 := ⟨k-1,by omega⟩
    have h := cubic_high_bound m (by omega)
    simpa only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] using h
  · intro k hk
    exact cubic_central_bound k (by omega)

/-- Actual normalized pure-cubic Borel coefficients satisfy the
quantitative all-mode barrier and converge to a strictly positive limit. -/
theorem actual_pure_cubic_third_limit :
    ∃ L : ℝ,Tendsto cubicX atTop (nhds L) ∧ 37/540≤L :=
  KGStokes.third_mode_limit cubicX cubicC cubicG cubicR actual_cubic_wiener_recurrence

/-- Nonzero original Stokes coefficient for the actual pure cubic.
No conditional Wiener recurrence or Abel endpoint hypothesis remains. -/
theorem actual_pure_cubic_stokes_nonzero :
    74*Real.pi/135≤(∑' k,stokesThirdSeriesTerm pureCubicCoefficient k).im ∧
    0<(∑' k,stokesThirdSeriesTerm pureCubicCoefficient k).im := by
  have hc : ∀ j,3≤j→Odd j→‖pureCubicCoefficient j‖≤(1:ℝ)*(1:ℝ)^j := by
    intro j hj hodd
    by_cases h : j=3
    · subst j;norm_num [pureCubicCoefficient_three,norm_div]
    · simp [pureCubicCoefficient,h]
  have hs := (actual_borel_lateral_stokes_series_formula pureCubicCoefficient 1 1 pureCubicCoefficient_three
    zero_le_one zero_le_one hc).1
  obtain ⟨L,hL,hpos⟩ := actual_pure_cubic_third_limit
  have h := cubic_stokes_sum_of_actual_limit L hL hs.of_norm
  rw [h,cubic_X0]
  have he : (((8*Real.pi:ℝ):ℂ)*Complex.I*((L:ℂ)-((0:ℝ):ℂ))).im=8*Real.pi*L := by
    simp [Complex.mul_im]
  change 74*Real.pi/135≤(((8*Real.pi:ℝ):ℂ)*Complex.I*((L:ℂ)-((0:ℝ):ℂ))).im ∧ _
  rw [he]
  have hb := mul_le_mul_of_nonneg_left hpos (by positivity : 0≤8*Real.pi)
  constructor
  · linarith
  · positivity

end KGActual
#print axioms KGActual.actual_cubic_wiener_recurrence
#print axioms KGActual.actual_pure_cubic_third_limit
#print axioms KGActual.actual_pure_cubic_stokes_nonzero
