import LLLGridConstant

namespace LLLCharge
noncomputable section

theorem envelopeConstant_square (n : ℕ) :
    (oscEnvelopeConstant n)^2 = (Real.exp 1/Real.sqrt Real.pi)*((n:ℝ)+2) := by
  unfold oscEnvelopeConstant
  exact Real.sq_sqrt (by positivity)

theorem imageFactor_upper (L : ℝ) {n N : ℕ} (h : n≤N) :
    imageFactor L n ≤ (66*Real.exp 1)*((N:ℝ)+2) *
      Real.exp (-L^2/(32*((N:ℝ)+2))) := by
  have hcast : (n:ℝ)≤N := by exact_mod_cast h
  have hn : (0:ℝ)≤n := Nat.cast_nonneg _
  have hN : (0:ℝ)≤N := Nat.cast_nonneg _
  unfold imageFactor
  have hrate : 0<oscEnvelopeRate n/2 := by unfold oscEnvelopeRate; positivity
  have HG := imageGridBound_linear_inv hrate
  have c1 : oscEnvelopeRate n/2 ≤ 1 := by
    unfold oscEnvelopeRate
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have Cinv : (4:ℝ)/(oscEnvelopeRate n/2)=8*(4*(n:ℝ)+6) := by
    unfold oscEnvelopeRate
    field_simp <;> norm_num
  have HC : imageGridBound (oscEnvelopeRate n/2) ≤ (66*Real.exp 1)*((N:ℝ)+2) := by
    refine HG.trans ?_
    rw [Cinv]
    have E := Real.exp_le_exp.mpr c1
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left E (by norm_num : (0:ℝ)≤2))
      (by positivity : (0:ℝ) ≤ 1+8*(4*(n:ℝ)+6))).trans
    have J : 2*(1+8*(4*(n:ℝ)+6)) ≤ 66*((N:ℝ)+2) := by linarith
    have H := mul_le_mul_of_nonneg_right J (Real.exp_pos 1).le
    nlinarith
  have HE : Real.exp (-oscEnvelopeRate n*L^2/8) ≤ Real.exp (-L^2/(32*((N:ℝ)+2))) := by
    apply Real.exp_le_exp.mpr
    have E : (1:ℝ)/(32*((N:ℝ)+2))≤oscEnvelopeRate n/8 := by
      unfold oscEnvelopeRate
      rw [div_div]
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    have F := mul_le_mul_of_nonneg_right E (sq_nonneg L)
    linarith [(show (-L^2)/(32*((N:ℝ)+2)) =
        -(1/(32*((N:ℝ)+2))*L^2) by ring)]
  exact (mul_le_mul HE HC (imageGridBound_linear_inv hrate |> fun _ =>
    by unfold imageGridBound; positivity) (by positivity)).trans_eq (mul_comm _ _)

theorem pairIntegralBound_poly (k N : ℕ) :
    pairIntegralBound k N ≤
      (4:ℝ)^k * (Real.exp 1/Real.sqrt Real.pi) * Real.sqrt (2*Real.pi) * ((N:ℝ)+2)^(k+2) := by
  unfold pairIntegralBound
  rw [envelopeConstant_square]
  have hN : (0:ℝ)≤N := Nat.cast_nonneg _
  have H : Real.sqrt (Real.pi/(2*oscEnvelopeRate N)) ≤ Real.sqrt (2*Real.pi)*((N:ℝ)+2) := by
    rw [← Real.sqrt_sq (show 0≤(N:ℝ)+2 by positivity),
      ← Real.sqrt_mul (by positivity : 0≤2*Real.pi)]
    apply Real.sqrt_le_sqrt
    unfold oscEnvelopeRate
    have E : Real.pi/(2*(1/(4*(N:ℝ)+6))) = Real.pi*(2*(N:ℝ)+3) := by field_simp; ring
    rw [E]
    have H := sq_nonneg ((N:ℝ)+1)
    have J : 2*(N:ℝ)+3 ≤ 2*((N:ℝ)+2)^2 := by nlinarith
    have HH := mul_le_mul_of_nonneg_left J Real.pi_pos.le
    nlinarith
  rw [mul_pow,pow_add]
  have Hk : ((N:ℝ)+1)^k ≤ ((N:ℝ)+2)^k :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have E := mul_le_mul (mul_le_mul_of_nonneg_left Hk (by positivity : 0≤(4:ℝ)^k)) H
    (Real.sqrt_nonneg _) (by positivity)
  have F := mul_le_mul_of_nonneg_right E
    (show 0≤(Real.exp 1/Real.sqrt Real.pi)*((N:ℝ)+2) by positivity)
  convert F using 1 <;> ring

#print axioms imageFactor_upper
#print axioms pairIntegralBound_poly
end
end LLLCharge
