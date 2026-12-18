import LLLHermiteUniform
import LLLAliasBound

namespace LLLCharge
noncomputable section

def oscEnvelopeConstant (n : ℕ) :=
    Real.sqrt ((Real.exp 1/Real.sqrt Real.pi)*((n:ℝ)+2))

def oscEnvelopeRate (n : ℕ) : ℝ := 1/(4*(n:ℝ)+6)

theorem oscillator_abs_gaussian_envelope (n : ℕ) (x : ℝ) :
    |oscillator n x| ≤ oscEnvelopeConstant n * Real.exp (-oscEnvelopeRate n*x^2) := by
  have h := oscillator_polynomial_gaussian_envelope n x
  have H := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul (by positivity : 0 ≤
    (Real.exp 1/Real.sqrt Real.pi)*((n:ℝ)+2))] at H
  have E : Real.sqrt (Real.exp (-x^2/(2*(n:ℝ)+3))) = Real.exp (-x^2/(4*(n:ℝ)+6)) := by
    have h : Real.exp (-x^2/(2*(n:ℝ)+3)) = (Real.exp (-x^2/(4*(n:ℝ)+6)))^2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
      ring
    rw [h, Real.sqrt_sq (Real.exp_pos _).le]
  rw [E] at H
  unfold oscEnvelopeConstant oscEnvelopeRate
  convert H using 3
  field_simp

def periodize (L a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt a * ∑' k : ℤ, oscillator n (x+(k:ℝ)*L)

theorem periodized_samples_absolutely_summable {L x : ℝ} (hL : 1≤L) (hx : |x|≤L/2)
    (n : ℕ) : Summable (fun k : ℤ => |oscillator n (x+(k:ℝ)*L)|) := by
  have hrate : 0<oscEnvelopeRate n := by unfold oscEnvelopeRate; positivity
  obtain ⟨_, H⟩ := alias_uniform_sum hrate
  have HS := ((H L x hL hx).1).mul_left (oscEnvelopeConstant n)
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k =>
    oscillator_abs_gaussian_envelope n (x+(k:ℝ)*L)) HS

theorem periodized_sample_eq_principal_plus_images {L x : ℝ} (hL : 1≤L) (hx : |x|≤L/2)
    (a : ℝ) (n : ℕ) :
    periodize L a n x = Real.sqrt a *
      (oscillator n x + ∑' k : {k : ℤ // k ∉ ({0} : Finset ℤ)}, oscillator n (x+(k:ℝ)*L)) := by
  have hs : Summable (fun k : ℤ => oscillator n (x+(k:ℝ)*L)) := by
    apply Summable.of_norm
    simpa [Real.norm_eq_abs] using periodized_samples_absolutely_summable hL hx n
  unfold periodize
  congr 1
  have H := hs.sum_add_tsum_subtype_compl ({0} : Finset ℤ)
  simpa only [Finset.sum_singleton,Int.cast_zero,zero_mul,add_zero,Finset.mem_singleton] using H.symm

#print axioms oscillator_abs_gaussian_envelope
#print axioms periodized_samples_absolutely_summable
end
end LLLCharge

namespace LLLCharge
noncomputable section

theorem image_gap {L x : ℝ} (hL : 1≤L) (hx : |x|≤L/2)
    {k : ℤ} (hk : k ≠ 0) :
    L/2 ≤ |x+(k:ℝ)*L| := by
  have hs : |(k:ℝ)*L| ≤ |x+(k:ℝ)*L|+|x| := by
    simpa [add_sub_cancel_left] using abs_sub (x+(k:ℝ)*L) x
  have hab : |(k:ℝ)|=(k.natAbs:ℝ) := by rw [Int.cast_natAbs,Int.cast_abs]
  rw [abs_mul,hab,abs_of_nonneg (by linarith : 0≤L)] at hs
  have J : 1 ≤ (k.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
  have H := mul_le_mul_of_nonneg_right J (show 0≤L by linarith)
  nlinarith

theorem one_image_exponential {L x : ℝ} (hL : 1≤L) (hx : |x|≤L/2)
    (n : ℕ) {k : ℤ} (hk : k ≠ 0) :
    |oscillator n (x+(k:ℝ)*L)| ≤
      oscEnvelopeConstant n * Real.exp (-oscEnvelopeRate n*L^2/8) *
        gridTerm (oscEnvelopeRate n/2) L x k := by
  refine (oscillator_abs_gaussian_envelope n _).trans ?_
  unfold gridTerm
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.exp_le_exp.mpr
  have h := image_gap hL hx hk
  have h' : L^2/4 ≤ (x+(k:ℝ)*L)^2 := by
    have E := mul_nonneg (show 0≤|x+(k:ℝ)*L|-L/2 by linarith)
      (show 0≤|x+(k:ℝ)*L|+L/2 by positivity)
    rw [← sq_abs (x+(k:ℝ)*L)]
    nlinarith
  have hc : 0≤oscEnvelopeRate n := by unfold oscEnvelopeRate; positivity
  have Q := mul_le_mul_of_nonneg_left h' hc
  linarith

#print axioms one_image_exponential
end
end LLLCharge
