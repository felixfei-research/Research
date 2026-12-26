import KleinGordonPureCubicLinearizedModes

open Finset
open scoped BigOperators
namespace KGActual
set_option maxHeartbeats 2300000

theorem cubicWeighted_reflection (m : ℕ) : reflection (cubicWeighted m)= -cubicWeighted m := by
  simp only [cubicWeighted,map_sum,map_mul,reflection_scalar,cubicW_reflection]
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem cubicRemainder_reflection (m : ℕ) (hm : 1≤m) : reflection (cubicRemainder m)= -cubicRemainder m := by
  have h := cubic_weighted_decomposition m hm
  have h' := congrArg reflection h
  rw [cubicWeighted_reflection,map_add,map_mul,map_mul,map_pow,cubicW_reflection,cubicW_reflection] at h'
  norm_num at h'
  rw [h] at h'
  rw [show reflection (3:Fourier)=3 by change reflection ((3:ℕ):Fourier)=((3:ℕ):Fourier);exact map_natCast reflection 3] at h'
  linear_combination -h'

theorem cubicR_coordinate_bound (m : ℕ) (hm : 1≤m) (n : ℤ) (hn : n≠0) :
    |sineCoordinate (cubicRemainder m) n|≤cubicR m :=
  sineCoordinate_abs_le _ (cubicRemainder_reflection m hm) n hn

theorem cubic_envelope_monotone (v w : ℕ→ℝ) (hv : ∀ n,0≤v n) (hw : ∀ n,v n≤w n) (m : ℕ) :
    KGStokes.envelope v m≤KGStokes.envelope w m := by
  have hw0 (n : ℕ) : 0≤w n := (hv n).trans (hw n)
  unfold KGStokes.envelope
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hw i) (cubic_w_nonneg _ _)) (hw _) (hv _) (mul_nonneg (cubic_w_nonneg _ _) (hw0 _))
  · apply Finset.sum_le_sum
    intro i hi
    have hh : (∑ j∈Finset.Ico 1 (m-i),KGStokes.w (m-i) j*v j*v (m-i-j))≤
        ∑ j∈Finset.Ico 1 (m-i),KGStokes.w (m-i) j*w j*w (m-i-j) := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hw _) (cubic_w_nonneg _ _)) (hw _) (hv _) (mul_nonneg (cubic_w_nonneg _ _) (hw0 _))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hw i) (cubic_w_nonneg _ _)) hh
      (Finset.sum_nonneg (fun j hj=>mul_nonneg (mul_nonneg (cubic_w_nonneg _ _) (hv _)) (hv _))) (mul_nonneg (cubic_w_nonneg _ _) (hw0 _))

theorem cubic_R_envelope (m : ℕ) :
    cubicR m≤KGStokes.envelope (KGStokes.vol cubicX cubicC cubicG) m :=
  (cubic_remainder_envelope m cubicW0_norm).trans
    (cubic_envelope_monotone _ _ (fun _=>fourierL1_nonneg _) cubicW_norm_bound m)

/-- Exact real sine-coordinate counterpart of the literal actual
coefficient recurrence. No imaginary part is discarded from the
actual pure-cubic sequence, whose sine coefficients are real. -/
theorem cubicW_sine_recurrence (m : ℕ) (n : ℤ) :
    sineCoordinate (cubicW m) n-(((n:ℝ)^2-1)/8)*sineCoordinate (cubicW (m+1)) n=
      (8/(3*((2*m+2:ℕ):ℝ)*((2*m+1:ℕ):ℝ)))*sineCoordinate (cubicWeighted m) n := by
  have he := cubicW_mode_recurrence m n
  let d : ℝ := ((n:ℝ)^2-1)/8
  let a : ℝ := 8/(3*((2*m+2:ℕ):ℝ)*((2*m+1:ℕ):ℝ))
  have hd : (d:ℂ)=((n:ℂ)^2-1)/8 := by unfold d;push_cast;rfl
  have ha : (a:ℂ)=8/(3*((2*m+2:ℕ):ℂ)*((2*m+1:ℕ):ℂ)) := by unfold a;push_cast;rfl
  rw [←hd,←ha] at he
  have hh := congrArg (fun z:ℂ=>((2*Complex.I)*z).re) he
  change ((2*Complex.I)*(cubicW m n-(d:ℂ)*cubicW (m+1) n)).re=
    ((2*Complex.I)*((a:ℂ)*cubicWeighted m n)).re at hh
  rw [mul_sub,Complex.sub_re,show 2*Complex.I*((d:ℂ)*cubicW (m+1) n)=(d:ℂ)*(2*Complex.I*cubicW (m+1) n) by ring,
    show 2*Complex.I*((a:ℂ)*cubicWeighted m n)=(a:ℂ)*(2*Complex.I*cubicWeighted m n) by ring] at hh
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hh
  exact hh

theorem cubic_weighted_sine_decomp (m : ℕ) (hm : 1≤m) (n : ℤ) :
    sineCoordinate (cubicWeighted m) n=3*sineCoordinate (cubicW 0^2*cubicW m) n+sineCoordinate (cubicRemainder m) n := by
  rw [cubic_weighted_decomposition m hm,cubic_sine_coord_add,show 3*cubicW 0^2*cubicW m=
    ((3:ℕ):Fourier)*(cubicW 0^2*cubicW m) by norm_num;ring,cubic_sine_coord_natCast]
  norm_num

theorem cubic_central_exact (m : ℕ) (hm : 1≤m) :
    KGStokes.E (m:ℝ)*cubicC m= -2*cubicX m+(8/3)*sineCoordinate (cubicRemainder m) 1 := by
  have he := cubicW_sine_recurrence m 1
  rw [cubic_weighted_sine_decomp m hm] at he
  have hl := cubic_sine_coord_central_linear (cubicW m) (cubicW_reflection m)
  norm_num at he
  push_cast at he
  have hden : 3*(2*(m:ℝ)+2)*(2*(m:ℝ)+1)≠0 := by positivity
  field_simp [hden] at he
  unfold KGStokes.E cubicC cubicX
  nlinarith only [he,hl]

theorem cubic_third_exact (m : ℕ) (hm : 1≤m) :
    cubicX (m+1)-(1-4/KGStokes.D ((m:ℝ)+1))*cubicX m=
      2/KGStokes.D ((m:ℝ)+1)*(cubicC m+sineCoordinate (cubicW m) 5)-
        8/(3*KGStokes.D ((m:ℝ)+1))*sineCoordinate (cubicRemainder m) 3 := by
  have he := cubicW_sine_recurrence m 3
  rw [cubic_weighted_sine_decomp m hm] at he
  have hl := cubic_sine_coord_third_linear (cubicW m)
  norm_num at he
  push_cast at he
  unfold KGStokes.D cubicX cubicC
  have h0 : (2*(m:ℝ)+2)≠0 := by positivity
  have h1 : (2*(m:ℝ)+1)≠0 := by positivity
  have h2 : (2*((m:ℝ)+1)-1)≠0 := by
    have hh : (0:ℝ)≤m := by positivity
    linarith
  have h3 : ((m:ℝ)+1)≠0 := by positivity
  field_simp [h0,h1,h2,h3] at he ⊢
  nlinarith only [he,hl]

theorem cubic_sine_five_high_bound (m : ℕ) : |sineCoordinate (cubicW m) 5|≤cubicG m := by
  have he : cubicHigh (cubicW m) 5=cubicW m 5 := by rw [cubicHigh_apply];norm_num
  have h := sineCoordinate_abs_le (cubicHigh (cubicW m))
    (cubicHigh_reflection _ (cubicW_reflection m)) 5 (by norm_num)
  unfold cubicG
  unfold sineCoordinate at h ⊢
  rwa [he] at h

theorem cubic_central_bound (m : ℕ) (hm : 1≤m) :
    KGStokes.E (m:ℝ)*|cubicC m|≤2*|cubicX m|+(8/3)*cubicR m := by
  have hE : 0≤KGStokes.E (m:ℝ) := by
    unfold KGStokes.E
    have h : (1:ℝ)≤m := by exact_mod_cast hm
    nlinarith
  have he := congrArg abs (cubic_central_exact m hm)
  rw [abs_mul,abs_of_nonneg hE] at he
  rw [he]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
    abs_of_nonneg (by norm_num : (0:ℝ)≤8/3)]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (cubicR_coordinate_bound m hm 1 (by norm_num)) (by norm_num)) _

theorem cubic_third_bound (m : ℕ) (hm : 1≤m) :
    |cubicX (m+1)-(1-4/KGStokes.D ((m:ℝ)+1))*cubicX m|≤
      2/KGStokes.D ((m:ℝ)+1)*(|cubicC m|+cubicG m)+
        8/(3*KGStokes.D ((m:ℝ)+1))*cubicR m := by
  have hD : 0<KGStokes.D ((m:ℝ)+1) := by
    unfold KGStokes.D
    have hh : (0:ℝ)≤m := by positivity
    exact mul_pos (by positivity) (by linarith)
  rw [cubic_third_exact m hm]
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul,abs_of_nonneg (by positivity : 0≤2/KGStokes.D ((m:ℝ)+1)),
    abs_of_nonneg (by positivity : 0≤8/(3*KGStokes.D ((m:ℝ)+1)))]
  exact add_le_add (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add_left (cubic_sine_five_high_bound m) _)) (by positivity))
    (mul_le_mul_of_nonneg_left (cubicR_coordinate_bound m hm 3 (by norm_num)) (by positivity))

end KGActual
#print axioms KGActual.cubic_R_envelope
#print axioms KGActual.cubic_central_bound
#print axioms KGActual.cubic_third_bound
