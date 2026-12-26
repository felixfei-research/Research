import KleinGordonPureCubicSineModes

open Finset
open scoped BigOperators
namespace KGActual
set_option maxHeartbeats 1800000

theorem cubicSine_sq :
    cubicW 0^2=AddMonoidAlgebra.single 2 (-1/4)+AddMonoidAlgebra.single 0 (1/2)+AddMonoidAlgebra.single (-2) (-1/4) := by
  have h : ((2*Complex.I)⁻¹)*((2*Complex.I)⁻¹)= -1/4 := by
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]
    norm_num
  have h' : ((2*Complex.I)⁻¹)*(-((2*Complex.I)⁻¹))=1/4 := by rw [mul_neg,h];ring
  have h'' : (-((2*Complex.I)⁻¹))*((2*Complex.I)⁻¹)=1/4 := by rw [neg_mul,h];ring
  have h''' : (-((2*Complex.I)⁻¹))*(-((2*Complex.I)⁻¹))= -1/4 := by rw [neg_mul_neg,h]
  rw [cubicW_zero]
  unfold cubicSine
  simp only [pow_two,add_mul,mul_add,AddMonoidAlgebra.single_mul_single,h,h',h'',h''']
  norm_num
  have he : (AddMonoidAlgebra.single 0 (1/4) : Fourier)+AddMonoidAlgebra.single 0 (1/4)=AddMonoidAlgebra.single 0 (1/2) := by
    rw [←AddMonoidAlgebra.single_add];norm_num
  rw [←he]
  abel

theorem cubicSine_sq_mul_apply (v : Fourier) (n : ℤ) :
    (cubicW 0^2*v) n=(-1/4:ℂ)*v (n-2)+(1/2:ℂ)*v n+(-1/4:ℂ)*v (n+2) := by
  rw [cubicSine_sq,add_mul,add_mul]
  change ((AddMonoidAlgebra.single 2 (-1/4):Fourier)*v) n+
    ((AddMonoidAlgebra.single 0 (1/2):Fourier)*v) n+
    ((AddMonoidAlgebra.single (-2) (-1/4):Fourier)*v) n=_
  simp [AddMonoidAlgebra.single_mul_apply]
  rw [show -2+n=n-2 by omega,show 2+n=n+2 by omega]

theorem cubic_sine_coord_add (p q : Fourier) (n : ℤ) :
    sineCoordinate (p+q) n=sineCoordinate p n+sineCoordinate q n := by
  unfold sineCoordinate
  change ((2*Complex.I)*(p n+q n)).re=_
  rw [mul_add,Complex.add_re]

theorem cubic_sine_coord_sub (p q : Fourier) (n : ℤ) :
    sineCoordinate (p-q) n=sineCoordinate p n-sineCoordinate q n := by
  unfold sineCoordinate
  change ((2*Complex.I)*(p n-q n)).re=_
  rw [mul_sub,Complex.sub_re]

theorem cubic_sine_coord_scalar (a : ℝ) (p : Fourier) (n : ℤ) :
    sineCoordinate (scalarFourier (a:ℂ)*p) n=a*sineCoordinate p n := by
  unfold sineCoordinate
  rw [scalarFourier_apply_mul,show 2*Complex.I*((a:ℂ)*p n)=(a:ℂ)*(2*Complex.I*p n) by ring,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem cubic_sine_coord_natCast (k : ℕ) (p : Fourier) (n : ℤ) :
    sineCoordinate ((k:Fourier)*p) n=(k:ℝ)*sineCoordinate p n := by
  have he : (k:Fourier)=scalarFourier ((k:ℝ):ℂ) := by
    rw [AddMonoidAlgebra.natCast_def];simp [scalarFourier]
  rw [he,cubic_sine_coord_scalar]
  
theorem cubic_sine_coord_central_linear (v : Fourier) (hv : reflection v= -v) :
    8*sineCoordinate (cubicW 0^2*v) 1=6*sineCoordinate v 1-2*sineCoordinate v 3 := by
  have hh := congrArg (fun p : Fourier=>p 1) hv
  change reflection v 1= -v 1 at hh
  rw [reflection_apply] at hh
  unfold sineCoordinate
  rw [cubicSine_sq_mul_apply]
  norm_num at hh ⊢
  rw [hh]
  simp only [Complex.add_re,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.add_im,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.div_re,Complex.div_im]
  ring

theorem cubic_sine_coord_third_linear (v : Fourier) :
    8*sineCoordinate (cubicW 0^2*v) 3=
      4*sineCoordinate v 3-2*sineCoordinate v 1-2*sineCoordinate v 5 := by
  unfold sineCoordinate
  rw [cubicSine_sq_mul_apply]
  norm_num
  ring

theorem cubicHigh_add (p q : Fourier) : cubicHigh (p+q)=cubicHigh p+cubicHigh q := by
  ext n
  change cubicHigh (p+q) n=cubicHigh p n+cubicHigh q n
  simp only [cubicHigh_apply]
  change _*(p n+q n)=_
  ring

theorem cubicHigh_scalar (a : ℂ) (p : Fourier) :
    cubicHigh (scalarFourier a*p)=scalarFourier a*cubicHigh p := by
  ext n
  simp only [cubicHigh_apply,scalarFourier_apply_mul]
  ring

theorem cubicHigh_sub (p q : Fourier) : cubicHigh (p-q)=cubicHigh p-cubicHigh q := by
  ext n
  change cubicHigh (p-q) n=cubicHigh p n-cubicHigh q n
  simp only [cubicHigh_apply]
  change _*(p n-q n)=_
  ring

theorem cubicHigh_first_zero : cubicHigh (cubicW 0^2*cubicSine 1)=0 := by
  ext n
  rw [cubicHigh_apply,cubicSine_sq_mul_apply]
  split_ifs with hn
  · have h1 : n-2≠1 := by omega
    have h2 : n-2≠ -1 := by omega
    have h3 : n≠1 := by omega
    have h4 : n≠ -1 := by omega
    have h5 : n+2≠1 := by omega
    have h6 : n+2≠ -1 := by omega
    rw [cubicSine_apply_other _ _ h1 h2,cubicSine_apply_other _ _ h3 h4,cubicSine_apply_other _ _ h5 h6]
    simp
  · simp

theorem cubicHigh_third_exact :
    cubicHigh (cubicW 0^2*cubicSine 3)=scalarFourier (-1/4)*cubicSine 5 := by
  ext n
  rw [cubicHigh_apply,cubicSine_sq_mul_apply,scalarFourier_apply_mul]
  split_ifs with hn
  · by_cases h5 : n=5
    · subst n
      rw [cubicSine_apply_pos 5 (by norm_num),
        show (5:ℤ)-2=3 by norm_num,cubicSine_apply_pos 3 (by norm_num),
        cubicSine_apply_other 3 5 (by norm_num) (by norm_num),
        cubicSine_apply_other 3 (5+2) (by norm_num) (by norm_num)]
      ring
    · by_cases h5' : n= -5
      · subst n
        rw [cubicSine_apply_neg 5 (by norm_num),
          cubicSine_apply_other 3 (-5-2) (by norm_num) (by norm_num),
          cubicSine_apply_other 3 (-5) (by norm_num) (by norm_num),
          show (-5:ℤ)+2= -3 by norm_num,cubicSine_apply_neg 3 (by norm_num)]
        ring
      · rw [cubicSine_apply_other 5 n h5 h5',
          cubicSine_apply_other 3 (n-2) (by omega) (by omega),
          cubicSine_apply_other 3 n (by omega) (by omega),
          cubicSine_apply_other 3 (n+2) (by omega) (by omega)]
        ring
  · rw [cubicSine_apply_other 5 n (by omega) (by omega),mul_zero,zero_mul]

theorem cubicHigh_sine_linear_bound (m : ℕ) :
    fourierL1 (cubicHigh (cubicW 0^2*cubicW m))≤cubicG m+|cubicX m|/4 := by
  have h := cubic_sine_decompose (cubicW m) (cubicW_imag m) (cubicW_reflection m) (cubicW_odd_modes m)
  conv_lhs => rw [h]
  rw [mul_add,mul_add,cubicHigh_add,cubicHigh_add,
    show cubicW 0^2*(scalarFourier (sineCoordinate (cubicW m) 1:ℂ)*cubicSine 1)=
      scalarFourier (sineCoordinate (cubicW m) 1:ℂ)*(cubicW 0^2*cubicSine 1) by ring,
    show cubicW 0^2*(scalarFourier (sineCoordinate (cubicW m) 3:ℂ)*cubicSine 3)=
      scalarFourier (sineCoordinate (cubicW m) 3:ℂ)*(cubicW 0^2*cubicSine 3) by ring,
    cubicHigh_scalar,cubicHigh_scalar,cubicHigh_first_zero,cubicHigh_third_exact,mul_zero,zero_add,←mul_assoc,scalarFourier_mul]
  refine (fourierL1_add_le _ _).trans ?_
  have h3 := fourierL1_scalar_mul_le ((sineCoordinate (cubicW m) 3:ℂ)*(-1/4)) (cubicSine 5)
  rw [cubicSine_norm 5 (by norm_num),mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs] at h3
  have hn : ‖(-1/4:ℂ)‖=1/4 := by norm_num [norm_div]
  rw [hn] at h3
  have hH := (cubicHigh_norm_le (cubicW 0^2*cubicHigh (cubicW m))).trans (fourierL1_mul_le _ _)
  have hS : fourierL1 (cubicW 0^2)≤1 := by rw [pow_two];exact (fourierL1_mul_le _ _).trans_eq (by rw [cubicW0_norm,mul_one])
  have hH' := hH.trans (mul_le_of_le_one_left (fourierL1_nonneg _) hS)
  unfold cubicG cubicX
  linarith

end KGActual
#print axioms KGActual.cubic_sine_coord_central_linear
#print axioms KGActual.cubic_sine_coord_third_linear
#print axioms KGActual.cubicHigh_sine_linear_bound
