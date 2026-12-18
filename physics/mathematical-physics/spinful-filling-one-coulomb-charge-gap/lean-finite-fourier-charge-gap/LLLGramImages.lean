import LLLImageRemainder

open scoped BigOperators
namespace LLLCharge
noncomputable section

def principalSample (a : ℝ) (j : ℕ) (x : ℝ) := Real.sqrt a * oscillator j x

def imageFactor (L : ℝ) (n : ℕ) :=
  Real.exp (-oscEnvelopeRate n*L^2/8)*imageGridBound (oscEnvelopeRate n/2)

def gramImageBound (L a : ℝ) (j l : ℕ) : ℝ :=
  a*oscEnvelopeConstant j*oscEnvelopeConstant l *
      (imageFactor L j+imageFactor L l+imageFactor L j*imageFactor L l)

theorem imageFactor_nonneg (L : ℝ) (n : ℕ) : 0 ≤ imageFactor L n := by
  unfold imageFactor imageGridBound
  exact mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => (Real.exp_pos _).le))

theorem abs_principalSample (a : ℝ) (n : ℕ) (x : ℝ) :
    |principalSample a n x| ≤ Real.sqrt a*oscEnvelopeConstant n := by
  unfold principalSample
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg a)
  refine (oscillator_abs_gaussian_envelope n x).trans ?_
  apply mul_le_of_le_one_right (Real.sqrt_nonneg _)
  apply Real.exp_le_one_iff.mpr
  have H : 0≤oscEnvelopeRate n := by unfold oscEnvelopeRate; positivity
  nlinarith [mul_nonneg H (sq_nonneg x)]

theorem image_product_error_general {p q v w A B e d : ℝ}
    (hA : 0≤A) (hB : 0≤B) (he : 0≤e) (hd : 0≤d)
    (hp : |p|≤A) (hq : |q|≤B)
    (hv : |v-p|≤A*e) (hw : |w-q|≤B*d) :
    |v*w-p*q|≤A*B*(e+d+e*d) := by
  rw [show v*w-p*q=(v-p)*q+p*(w-q)+(v-p)*(w-q) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul]
  have H1 := mul_le_mul hv hq (abs_nonneg q) (mul_nonneg hA he)
  have H2 := mul_le_mul hp hw (abs_nonneg (w-q)) hA
  have H3 := mul_le_mul hv hw (abs_nonneg (w-q)) (mul_nonneg hA he)
  nlinarith only [H1,H2,H3]

theorem actual_periodized_product_error {L a x : ℝ} (hL : 1≤L) (hx : |x|≤L/2)
    (ha : 0≤a) (j l : ℕ) :
    |periodize L a j x * periodize L a l x -
      a*(oscillator j x*oscillator l x)| ≤ gramImageBound L a j l := by
  have H := image_product_error_general
    (mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg _))
    (imageFactor_nonneg L j) (imageFactor_nonneg L l)
    (abs_principalSample a j x) (abs_principalSample a l x)
    (show |periodize L a j x-principalSample a j x| ≤
        (Real.sqrt a*oscEnvelopeConstant j)*imageFactor L j by
      simpa [principalSample,imageFactor,mul_assoc] using periodized_image_remainder hL hx ha j)
    (show |periodize L a l x-principalSample a l x| ≤
        (Real.sqrt a*oscEnvelopeConstant l)*imageFactor L l by
      simpa [principalSample,imageFactor,mul_assoc] using periodized_image_remainder hL hx ha l)
  unfold principalSample at H
  have hs : Real.sqrt a*Real.sqrt a=a := by rw [← pow_two,Real.sq_sqrt ha]
  have E : (Real.sqrt a*oscillator j x)*(Real.sqrt a*oscillator l x) =
      a*(oscillator j x*oscillator l x) := by linear_combination oscillator j x*oscillator l x*hs
  rw [E] at H
  calc
    _ ≤ (Real.sqrt a*oscEnvelopeConstant j)*(Real.sqrt a*oscEnvelopeConstant l)*
        (imageFactor L j+imageFactor L l+imageFactor L j*imageFactor L l) := H
    _ = _ := by
      unfold gramImageBound
      linear_combination (oscEnvelopeConstant j)*(oscEnvelopeConstant l)*
        (imageFactor L j+imageFactor L l+imageFactor L j*imageFactor L l) * hs

#print axioms actual_periodized_product_error
end
end LLLCharge
