import KleinGordonPureCubicHighRecurrence

open Finset
open scoped BigOperators
namespace KGActual
set_option maxHeartbeats 2500000

theorem cubic_sine_coord_self (n : ℤ) (hn : n≠0) : sineCoordinate (cubicSine n) n=1 := by
  unfold sineCoordinate
  rw [cubicSine_apply_pos _ hn,mul_inv_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ)≠0) Complex.I_ne_zero)]
  rfl

theorem cubic_sine_coord_other (n m : ℤ) (h1 : m≠n) (h2 : m≠ -n) :
    sineCoordinate (cubicSine n) m=0 := by
  unfold sineCoordinate
  rw [cubicSine_apply_other _ _ h1 h2,mul_zero,Complex.zero_re]

theorem cubicHigh_sine_low (n : ℤ) (hn : n.natAbs<5) : cubicHigh (cubicSine n)=0 := by
  ext j
  rw [cubicHigh_apply]
  split_ifs with hj
  · have h1 : j≠n := by intro h;rw [h] at hj;omega
    have h2 : j≠ -n := by intro h;rw [h,Int.natAbs_neg] at hj;omega
    rw [cubicSine_apply_other _ _ h1 h2,mul_zero];rfl
  · rw [zero_mul];rfl

theorem cubicHigh_sine_five : cubicHigh (cubicSine 5)=cubicSine 5 := by
  ext j
  rw [cubicHigh_apply]
  split_ifs with hj
  · rw [one_mul]
  · rw [cubicSine_apply_other _ _ (by omega) (by omega),mul_zero]

theorem cubic_X0 : cubicX 0=0 := by unfold cubicX;rw [cubicW_zero,cubic_sine_coord_other 1 3 (by norm_num) (by norm_num)]
theorem cubic_C0 : cubicC 0=1 := by unfold cubicC;rw [cubicW_zero,cubic_sine_coord_self 1 (by norm_num)]
theorem cubic_G0 : cubicG 0=0 := by unfold cubicG;rw [cubicW_zero,cubicHigh_sine_low 1 (by norm_num),fourierL1_zero]

theorem cubic_weighted_zero : cubicWeighted 0=cubicW 0^3 := by
  unfold cubicWeighted cubicWeight
  norm_num [scalarFourier_one]
  ring

theorem cubic_remainder_one : cubicRemainder 1=0 := by
  unfold cubicRemainder cubicPairRemainder cubicTripleRemainder
  norm_num

theorem cubic_R1 : cubicR 1=0 := by unfold cubicR;rw [cubic_remainder_one,fourierL1_zero]

theorem cubic_X1 : cubicX 1=1/3 := by
  have he := cubicW_sine_recurrence 0 3
  rw [cubic_weighted_zero,show cubicW 0^3=cubicW 0^2*cubicW 0 by ring] at he
  have hl := cubic_sine_coord_third_linear (cubicW 0)
  change 8*sineCoordinate (cubicW 0^2*cubicW 0) 3=4*cubicX 0-2*cubicC 0-2*sineCoordinate (cubicW 0) 5 at hl
  rw [cubic_X0,cubic_C0,cubicW_zero,cubic_sine_coord_other 1 5 (by norm_num) (by norm_num)] at hl
  change cubicX 0-(((3:ℝ)^2-1)/8)*cubicX 1=(8/(3*((2*0+2:ℕ):ℝ)*((2*0+1:ℕ):ℝ)))*sineCoordinate (cubicW 0^2*cubicW 0) 3 at he
  rw [cubic_X0] at he
  norm_num at he hl
  -- The leading value on the right of the recurrence is identical.
  have h0 : cubicW 0=cubicSine 1 := cubicW_zero
  rw [h0] at he
  linarith

theorem cubic_C1 : cubicC 1= -1/9 := by
  have he := cubic_central_exact 1 (by norm_num)
  rw [cubic_X1,cubic_remainder_one] at he
  norm_num [KGStokes.E,sineCoordinate] at he
  linarith

theorem cubic_high_W1_zero : cubicHigh (cubicW 1)=0 := by
  rw [show (1:ℕ)=0+1 by rfl,cubic_high_exact 0,cubicHigh_sub,cubicHigh_scalar,cubic_weighted_zero,
    show cubicW 0^3=cubicW 0^2*cubicW 0 by ring]
  have h0 : cubicHigh (cubicW 0)=0 := by rw [cubicW_zero,cubicHigh_sine_low 1 (by norm_num)]
  have h1 : cubicHigh (cubicW 0^2*cubicW 0)=0 := by
    rw [show cubicW 0^2*cubicW 0=cubicW 0^2*cubicSine 1 by rw [←cubicW_zero]]
    exact cubicHigh_first_zero
  rw [h0,h1,mul_zero,sub_zero]
  ext n
  rw [diagonal_apply]
  simp

theorem cubic_G1 : cubicG 1=0 := by unfold cubicG;rw [cubic_high_W1_zero,fourierL1_zero]

theorem cubic_W1_exact :
    cubicW 1=scalarFourier (-1/9)*cubicSine 1+scalarFourier (1/3)*cubicSine 3 := by
  have he := cubic_sine_decompose (cubicW 1) (cubicW_imag 1) (cubicW_reflection 1) (cubicW_odd_modes 1)
  change cubicW 1=scalarFourier (cubicC 1:ℂ)*cubicSine 1+scalarFourier (cubicX 1:ℂ)*cubicSine 3+cubicHigh (cubicW 1) at he
  rw [cubic_C1,cubic_X1,cubic_high_W1_zero,add_zero] at he
  push_cast at he
  exact he

theorem cubic_W1_five : sineCoordinate (cubicW 1) 5=0 := by
  rw [cubic_W1_exact,cubic_sine_coord_add]
  unfold sineCoordinate
  rw [scalarFourier_apply_mul,scalarFourier_apply_mul,cubicSine_apply_other 1 5 (by norm_num) (by norm_num),
    cubicSine_apply_other 3 5 (by norm_num) (by norm_num)]
  simp

theorem cubic_X2 : cubicX 2=11/54 := by
  have h := cubic_third_exact 1 (by norm_num)
  rw [cubic_X1,cubic_C1,cubic_W1_five,cubic_remainder_one] at h
  norm_num [KGStokes.D,sineCoordinate] at h
  linarith

theorem cubicHigh_W2_exact : cubicHigh (cubicW 2)=scalarFourier (1/54)*cubicSine 5 := by
  rw [show (2:ℕ)=1+1 by rfl,cubic_high_exact 1,cubicHigh_sub,cubicHigh_scalar,cubic_weighted_decomposition 1 (by norm_num),
    cubic_remainder_one,add_zero,cubic_high_W1_zero]
  have h3 : (3:Fourier)=scalarFourier 3 := by
    change ((3:ℕ):Fourier)=scalarFourier ((3:ℕ):ℂ)
    rw [AddMonoidAlgebra.natCast_def];rfl
  rw [h3,show scalarFourier 3*cubicW 0^2*cubicW 1=scalarFourier 3*(cubicW 0^2*cubicW 1) by ring,cubicHigh_scalar,cubic_W1_exact,mul_add,
    show cubicW 0^2*(scalarFourier (-1/9)*cubicSine 1)=scalarFourier (-1/9)*(cubicW 0^2*cubicSine 1) by ring,
    show cubicW 0^2*(scalarFourier (1/3)*cubicSine 3)=scalarFourier (1/3)*(cubicW 0^2*cubicSine 3) by ring,
    cubicHigh_add,cubicHigh_scalar,cubicHigh_scalar,cubicHigh_first_zero,cubicHigh_third_exact,mul_zero,zero_add]
  simp only [←mul_assoc,scalarFourier_mul]
  norm_num
  ext n
  rw [diagonal_apply,scalarFourier_apply_mul]
  change cubicDInv n*(-((scalarFourier _*cubicSine 5) n))=(1/54:ℂ)*cubicSine 5 n
  rw [scalarFourier_apply_mul]
  by_cases h1 : n=5
  · subst n;norm_num [cubicDInv];ring
  by_cases h2 : n= -5
  · subst n;norm_num [cubicDInv];ring
  · rw [cubicSine_apply_other _ _ h1 h2];ring

theorem cubic_G2 : cubicG 2=1/54 := by
  unfold cubicG
  rw [cubicHigh_W2_exact]
  -- The single sine is supported on exactly ±5.
  have hs : (scalarFourier (1/54)*cubicSine 5).support⊆({5,-5}:Finset ℤ) := by
    intro n hn
    by_contra! hc
    rw [Finset.mem_insert,Finset.mem_singleton,not_or] at hc
    apply (Finsupp.mem_support_iff.mp hn)
    rw [scalarFourier_apply_mul,cubicSine_apply_other _ _ hc.1 hc.2,mul_zero]
  rw [fourierL1_enlarge _ _ hs,Finset.sum_insert (by decide),Finset.sum_singleton,scalarFourier_apply_mul,scalarFourier_apply_mul,
    cubicSine_apply_pos 5 (by norm_num),cubicSine_apply_neg 5 (by norm_num)]
  norm_num [norm_mul,norm_div,norm_inv]
  
theorem cubic_remainder_two : cubicRemainder 2=scalarFourier (1/2)*cubicW 0*cubicW 1^2 := by
  unfold cubicRemainder cubicPairRemainder cubicTripleRemainder
  rw [show Finset.Ico 1 2={1} by decide,Finset.sum_singleton,Finset.sum_singleton]
  norm_num [KGStokes.w,Nat.choose]
  have h3 : (3:Fourier)=scalarFourier 3 := by
    change ((3:ℕ):Fourier)=scalarFourier ((3:ℕ):ℂ)
    rw [AddMonoidAlgebra.natCast_def];rfl
  rw [h3,←mul_assoc,←mul_assoc,←mul_assoc,scalarFourier_mul]
  ring

end KGActual
#print axioms KGActual.cubic_W1_exact
#print axioms KGActual.cubicHigh_W2_exact
#print axioms KGActual.cubic_remainder_two
