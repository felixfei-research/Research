import RubinsteinDukeSimpleWalkFinite
open Filter
open scoped Topology
namespace RubinsteinDuke

theorem rd_sign_word_characteristic_exact (k:ℕ)(θ:ℝ):
    rdSignWordExpectation k (fun as=>Complex.exp (((θ*(rdSignWordTotal as:ℝ)):ℝ)*Complex.I))=
      (Real.cos θ:ℂ)^k:=by
  induction k with
  | zero=>simp [rdSignWordExpectation,rdSignWordTotal]
  | succ k ih=>
    simp only [rdSignWordExpectation,rdSignWordTotal,rdSign,Bool.false_eq_true,if_false,if_true,Int.cast_add,Int.cast_neg,Int.cast_one]
    have H1:(fun as:List Bool=>Complex.exp ((θ*(-1+(rdSignWordTotal as:ℝ)):ℝ)*Complex.I))=
      (fun as=>Complex.exp ((-θ:ℝ)*Complex.I)*Complex.exp ((θ*(rdSignWordTotal as:ℝ):ℝ)*Complex.I)):=by
      funext as;rw [←Complex.exp_add];congr 1;push_cast;ring
    have H2:(fun as:List Bool=>Complex.exp ((θ*(1+(rdSignWordTotal as:ℝ)):ℝ)*Complex.I))=
      (fun as=>Complex.exp ((θ:ℂ)*Complex.I)*Complex.exp ((θ*(rdSignWordTotal as:ℝ):ℝ)*Complex.I)):=by
      funext as;rw [←Complex.exp_add];congr 1;push_cast;ring
    rw [H1,H2,rd_sign_word_smul,rd_sign_word_smul,ih]
    rw [Complex.exp_mul_I,Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_cos,pow_succ]
    ring

theorem rd_cos_quadratic_error (x:ℝ)(hx:|x|≤1):
    |Real.cos x-(1-x^2/2)|≤|x|^3:=by
  have H:=rd_imaginary_exp_third_remainder x hx
  have E:=Complex.abs_re_le_norm (Complex.exp ((x:ℂ)*Complex.I)-(1+(x:ℂ)*Complex.I-(x:ℂ)^2/2))
  have He:(Complex.exp ((x:ℂ)*Complex.I)-(1+(x:ℂ)*Complex.I-(x:ℂ)^2/2)).re=Real.cos x-(1-x^2/2):=by
    rw [Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re,Complex.sin_ofReal_im,pow_two,Complex.mul_re]
  rw [He] at E
  exact E.trans H

theorem rd_real_exp_quadratic_error (y:ℝ)(hy:|y|≤1):
    |Real.exp y-(1+y+y^2/2)|≤|y|^3:=by
  have H:=rd_complex_exp_third_remainder (y:ℂ) (by simpa [Real.norm_eq_abs] using hy)
  have He:Complex.exp (y:ℂ)-(1+(y:ℂ)+(y:ℂ)^2/2)=(Real.exp y-(1+y+y^2/2):ℝ):=by
    push_cast
    rfl
  rw [He,Complex.norm_real,Real.norm_eq_abs] at H
  simpa [Complex.norm_real,Real.norm_eq_abs] using H


theorem rd_cos_gaussian_step_error (x:ℝ)(hx:|x|≤1):
    |Real.cos x-Real.exp (-x^2/2)|≤2*|x|^3:=by
  have h1:|(-x^2/2)|≤1:=by
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_neg,abs_of_nonneg (sq_nonneg x),←sq_abs]
    nlinarith [abs_nonneg x]
  have H:=rd_real_exp_quadratic_error (-x^2/2) h1
  have Hcos:=rd_cos_quadratic_error x hx
  have Hx:|x|^2=x^2:=sq_abs _
  have Hpow:∀ j:ℕ,3≤j→|x|^j≤|x|^3:=fun j hj=>pow_le_pow_of_le_one (abs_nonneg _) hx hj
  have Hexp:|Real.exp (-x^2/2)-(1-x^2/2)|≤|x|^3:=by
    have He:Real.exp (-x^2/2)-(1-x^2/2)=
      (Real.exp (-x^2/2)-(1+(-x^2/2)+(-x^2/2)^2/2))+(-x^2/2)^2/2:=by ring
    rw [He]
    have Hbound:|(-x^2/2)|^3+|(-x^2/2)^2/2|≤|x|^3:=by
      rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_neg,abs_of_nonneg (sq_nonneg x),
        abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))]
      have H4:=Hpow 4 (by omega)
      have H6:=Hpow 6 (by omega)
      rw [show x^2=|x|^2 by exact (sq_abs x).symm]
      nlinarith only [H4,H6,show 0≤|x|^3 by positivity]
    exact (abs_add_le _ _).trans ((add_le_add_right H _).trans Hbound)
  rw [show Real.cos x-Real.exp (-x^2/2)=(Real.cos x-(1-x^2/2))-(Real.exp (-x^2/2)-(1-x^2/2)) by ring]
  exact (abs_sub _ _).trans (by linarith)

theorem rd_real_power_difference (a b:ℝ)(ha:|a|≤1)(hb:|b|≤1)(k:ℕ):
    |a^k-b^k|≤(k:ℝ)*|a-b|:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [pow_succ',pow_succ',show a*a^k-b*b^k=a*(a^k-b^k)+(a-b)*b^k by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_pow]
    have H1:|a| * |a^k-b^k|≤(k:ℝ)*|a-b|:=
      (mul_le_of_le_one_left (abs_nonneg _) ha).trans ih
    have H2:|a-b| * |b|^k≤|a-b|:=mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hb)
    push_cast
    linarith

theorem rd_cos_power_gaussian_error (x:ℝ)(hx:|x|≤1)(k:ℕ):
    |Real.cos x^k-Real.exp (-((k:ℝ)*x^2/2))|≤2*(k:ℝ)*|x|^3:=by
  have h1:|Real.cos x|≤1:=abs_le.mpr ⟨Real.neg_one_le_cos x,Real.cos_le_one x⟩
  have h2:|Real.exp (-x^2/2)|≤1:=by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  have H:=rd_real_power_difference (Real.cos x) (Real.exp (-x^2/2)) h1 h2 k
  have Hexp:(Real.exp (-x^2/2))^k=Real.exp (-((k:ℝ)*x^2/2)):=by
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  rw [Hexp] at H
  exact H.trans ((mul_le_mul_of_nonneg_left (rd_cos_gaussian_step_error x hx) (Nat.cast_nonneg _)).trans_eq (by ring))
end RubinsteinDuke
#print axioms RubinsteinDuke.rd_sign_word_characteristic_exact
#print axioms RubinsteinDuke.rd_cos_power_gaussian_error
