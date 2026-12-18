import LLLGramPolynomial

namespace LLLCharge
noncomputable section

def Hconst := Real.exp 1/Real.sqrt Real.pi
def Iconst := 66*Real.exp 1

def gramExponent (L : ℝ) (N : ℕ) := Real.exp (-L^2/(36*((N:ℝ)+2)))

theorem gramExponent_le_one (L : ℝ) (N : ℕ) : gramExponent L N ≤ 1 := by
  unfold gramExponent
  apply Real.exp_le_one_iff.mpr
  rw [neg_div]
  exact neg_nonpos.mpr (by positivity)

theorem imageFactor_upper36 (L : ℝ) {n N : ℕ} (h : n≤N) :
    imageFactor L n ≤ Iconst*((N:ℝ)+2)*gramExponent L N := by
  refine (imageFactor_upper L h).trans ?_
  unfold Iconst gramExponent
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have E : (1:ℝ)/(36*((N:ℝ)+2)) ≤ 1/(32*((N:ℝ)+2)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have F := mul_le_mul_of_nonneg_left E (sq_nonneg L)
  simp only [mul_one_div] at F
  rw [neg_div,neg_div]
  linarith

theorem oscillator_constants_product_le {j l N : ℕ} (hj : j≤N) (hl : l≤N) :
    oscEnvelopeConstant j*oscEnvelopeConstant l ≤ Hconst*((N:ℝ)+2) := by
  have J := envelopeConstant_square j
  have K := envelopeConstant_square l
  have hj' : (j:ℝ)≤N := by exact_mod_cast hj
  have hl' : (l:ℝ)≤N := by exact_mod_cast hl
  have hH : 0≤Hconst := by unfold Hconst; positivity
  have HJ := mul_le_mul_of_nonneg_left hj' hH
  have HK := mul_le_mul_of_nonneg_left hl' hH
  have E := sq_nonneg (oscEnvelopeConstant j-oscEnvelopeConstant l)
  unfold Hconst at *
  nlinarith

theorem gram_image_term_upper {j l N : ℕ} (hj : j≤N) (hl : l≤N)
    {L a : ℝ} (ha : 0≤a) (ha' : a≤1) :
    gramImageBound L a j l ≤ Hconst*(2*Iconst+Iconst^2)*((N:ℝ)+2)^3*gramExponent L N := by
  let B : ℝ := (N:ℝ)+2
  let E := gramExponent L N
  have epos : 0≤E := Real.exp_pos _ |>.le
  have e1 : E≤1 := gramExponent_le_one L N
  have b1 : 1≤B := by dsimp [B]; have H : (0:ℝ)≤N := Nat.cast_nonneg _; linarith
  have i0 : 0≤Iconst := by unfold Iconst; positivity
  have h0 : 0≤Hconst := by unfold Hconst; positivity
  have H1 := imageFactor_upper36 L hj
  have H2 := imageFactor_upper36 L hl
  have H3 := mul_le_mul H1 H2 (imageFactor_nonneg L l) (by dsimp [E,B]; positivity : 0≤Iconst*B*E)
  have H4 : E^2≤E := by nlinarith [mul_nonneg epos (sub_nonneg.mpr e1)]
  have H5 : imageFactor L j + imageFactor L l + imageFactor L j*imageFactor L l ≤
      (2*Iconst+Iconst^2)*B^2*E := by
    have J := mul_le_mul_of_nonneg_left H4 (by positivity : 0≤Iconst^2*B^2)
    have K := mul_le_mul_of_nonneg_left
      (show B≤B^2 by nlinarith [mul_nonneg (show 0≤B by linarith) (sub_nonneg.mpr b1)])
      (by positivity : 0≤2*Iconst*E)
    dsimp [E,B] at *
    nlinarith
  have HA : a*oscEnvelopeConstant j*oscEnvelopeConstant l ≤ Hconst*B := by
    rw [mul_assoc]
    refine (mul_le_of_le_one_left (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ha').trans ?_
    exact oscillator_constants_product_le hj hl
  have HP : 0 ≤ imageFactor L j+imageFactor L l+imageFactor L j*imageFactor L l :=
    add_nonneg (add_nonneg (imageFactor_nonneg _ _) (imageFactor_nonneg _ _))
      (mul_nonneg (imageFactor_nonneg _ _) (imageFactor_nonneg _ _))
  have J := mul_le_mul HA H5 HP (mul_nonneg h0 (by linarith))
  unfold gramImageBound
  refine J.trans_eq ?_
  dsimp [B,E]
  ring

#print axioms gram_image_term_upper
end
end LLLCharge

namespace LLLCharge
noncomputable section

theorem tail_grid_term_upper {N : ℕ} {L a M : ℝ}
    (ha : 0<a) (ha' : a≤1) (hM : 1≤M) (hMa : 1/a^2≤M) :
    tailGridBound N L a ≤ (34*Real.exp 1*Hconst)*((N:ℝ)+2)^2*M*gramExponent L N := by
  let B : ℝ := (N:ℝ)+2
  let E := gramExponent L N
  let c := oscEnvelopeRate N*a^2
  have b1 : 1≤B := by dsimp [B]; have H : (0:ℝ)≤N := Nat.cast_nonneg _; linarith
  have h1 : 0<c := by dsimp [c,oscEnvelopeRate]; positivity
  have h2 : c≤1 := by
    dsimp [c,oscEnvelopeRate]
    have A : a^2≤1 := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha')]
    rw [one_div_mul_eq_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have E1 : 4/c = 4*(4*(N:ℝ)+6)*(1/a^2) := by dsimp [c,oscEnvelopeRate]; field_simp
  have HC : imageGridBound c ≤ (34*Real.exp 1)*B*M := by
    refine (imageGridBound_linear_inv h1).trans ?_
    have H := mul_le_mul (Real.exp_le_exp.mpr h2) (show 1+4/c ≤ 17*B*M by
      rw [E1]
      have A := mul_le_mul_of_nonneg_left hMa (show (0:ℝ)≤4*(4*(N:ℝ)+6) by positivity)
      have J : (1:ℝ)≤B*M := by nlinarith [mul_nonneg (sub_nonneg.mpr b1) (sub_nonneg.mpr hM)]
      have K : 4*(4*(N:ℝ)+6)*M ≤16*B*M := by
        dsimp [B]
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith) (by positivity) (Real.exp_pos _).le
    linarith
  have HE : Real.exp (-oscEnvelopeRate N*L^2/9) ≤ E := by
    unfold E gramExponent oscEnvelopeRate
    apply Real.exp_le_exp.mpr
    have H : (1:ℝ)/(36*((N:ℝ)+2)) ≤ 1/(4*(N:ℝ)+6)/9 := by
      rw [div_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have J := mul_le_mul_of_nonneg_right H (sq_nonneg L)
    have E' : -(1/(4*(N:ℝ)+6))*L^2/9 = -(1/(4*(N:ℝ)+6)/9)*L^2 := by ring
    rw [E',neg_div]
    linarith [show L^2/(36*((N:ℝ)+2)) = 1/(36*((N:ℝ)+2))*L^2 by ring]
  unfold tailGridBound
  rw [envelopeConstant_square]
  have J := mul_le_mul HC HE
    (Real.exp_pos _).le (by positivity : 0≤(34*Real.exp 1)*B*M)
  have J' := mul_le_mul_of_nonneg_left J (show 0≤Hconst*B by unfold Hconst; positivity)
  convert J' using 1 <;> dsimp [Hconst,B,c,E] <;> ring

#print axioms tail_grid_term_upper
end
end LLLCharge
