import LLLGramRate
import Mathlib.Analysis.Real.Pi.Bounds

namespace LLLCharge
noncomputable section

def expoGridConst : ℝ := (Nat.factorial 12:ℝ)*36^12
def fullGramConstant : ℝ :=
  (Hconst*(2*Iconst+Iconst^2)+34*Real.exp 1*Hconst)*expoGridConst +
    (4:ℝ)^16*Hconst*Real.sqrt (2*Real.pi)*frequencyConstant 16/(2*Real.pi)^8

theorem fullGramConstant_nonneg : 0≤fullGramConstant := by
  unfold fullGramConstant Hconst Iconst expoGridConst
  have H : 0≤frequencyConstant 16 := tsum_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  positivity

theorem tiny_exponential_grid {M : ℝ} {N : ℕ} {L : ℝ}
    (hM : 1≤M) (hN : ((N:ℝ)+2)^32≤M) (hL : M≤L^2) :
    M*((N:ℝ)+2)^3*gramExponent L N ≤ expoGridConst/M^7 := by
  let B : ℝ := (N:ℝ)+2
  have b0 : 0<B := by dsimp [B]; positivity
  have b1 : 1≤B := by dsimp [B]; have H := Nat.cast_nonneg (α := ℝ) N; linarith
  have E := exp_window_inverse_bound (show 0<M by linarith) b0 hL
  have H : B^15≤M := pow_small_from_pow32 b1 hN (by decide)
  change M*B^3*gramExponent L N ≤ _
  calc
    _ ≤ M*B^3*(expoGridConst*B^12/M^12) :=
      mul_le_mul_of_nonneg_left E (by positivity)
    _ = (expoGridConst*B^15)/M^11 := by field_simp
    _ ≤ (expoGridConst*M)/M^11 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H (by unfold expoGridConst; positivity))
        (by positivity)
    _ = expoGridConst/M^10 := by field_simp
    _ ≤ _ := by
      exact div_le_div_of_nonneg_left (by unfold expoGridConst; positivity)
        (by positivity) (pow_le_pow_right₀ hM (by decide : 7≤10))

/-- Actual periodized Hermite Gram entry converges faster than the needed
power uniformly on a window containing all fixed logarithmic windows. -/
theorem actual_periodized_gram_power {M j l N : ℕ} (hM : 3≤M)
    (hN : ((N:ℝ)+2)^32≤M) (hj : j+16≤N) (hl : l+16≤N)
    {a L : ℝ} (ha : 0<a) (ha' : a≤1) (hML : (M:ℝ)*a=L)
    (hMa : (M:ℝ)*a^2=2*Real.pi) :
    |actual_sampled_gram M L a j l - (if j=l then 1 else 0)| ≤
      fullGramConstant/(M:ℝ)^7 := by
  have hM' : (1:ℝ)≤M := by exact_mod_cast (show 1≤M by omega)
  have hL1 : (M:ℝ)≤L^2 := by
    rw [← hML, mul_pow, pow_two (M:ℝ),mul_assoc,hMa]
    have H := mul_le_mul_of_nonneg_left (show (1:ℝ)≤2*Real.pi by linarith [Real.pi_gt_three])
      (Nat.cast_nonneg (α := ℝ) M)
    simpa only [mul_one] using H
  have hL : 1≤L := by
    have hp : 0<L := by rw [← hML]; positivity
    nlinarith
  have haM : (1:ℝ)/a^2≤M := by
    apply (div_le_iff₀ (pow_pos ha _)).mpr
    rw [hMa]
    linarith [Real.pi_gt_three]
  have H := actual_periodized_gram_entry (k := 16) hM (by decide) hj hl hL ha hML
  refine H.trans ?_
  have EI := gram_image_term_upper (j := j) (l := l) (N := N)
    (by omega) (by omega) (L := L) ha.le ha'
  have ET := tail_grid_term_upper (N := N) (L := L) ha ha' hM' haM
  have EF := frequency_error_power (by positivity : (0:ℝ)<M) ha hMa hN
  have EX := tiny_exponential_grid hM' hN hL1
  have hEI : (M:ℝ)*gramImageBound L a j l ≤
      Hconst*(2*Iconst+Iconst^2)*expoGridConst/(M:ℝ)^7 := by
    have C : 0≤Hconst*(2*Iconst+Iconst^2) := by unfold Hconst Iconst; positivity
    have HH := mul_le_mul_of_nonneg_left EI (Nat.cast_nonneg (α := ℝ) M)
    refine HH.trans ?_
    have G := mul_le_mul_of_nonneg_left EX C
    convert G using 1 <;> ring
  have hET : a*tailGridBound N L a ≤ (34*Real.exp 1*Hconst)*expoGridConst/(M:ℝ)^7 := by
    let B : ℝ := (N:ℝ)+2
    have b1 : 1≤B := by dsimp [B]; have G := Nat.cast_nonneg (α := ℝ) N; linarith
    have b2 : B^2≤B^3 := pow_le_pow_right₀ b1 (by decide)
    have CE : 0≤34*Real.exp 1*Hconst := by unfold Hconst; positivity
    have Hpos : 0≤tailGridBound N L a := by unfold tailGridBound imageGridBound; positivity
    refine (mul_le_of_le_one_left Hpos ha').trans (ET.trans ?_)
    have J := mul_le_mul_of_nonneg_left b2 CE
    have J' := mul_le_mul_of_nonneg_right J (show 0≤(M:ℝ)*gramExponent L N by
      unfold gramExponent; positivity)
    calc
      _ = (34*Real.exp 1*Hconst)*B^2*((M:ℝ)*gramExponent L N) := by dsimp [B]; ring
      _ ≤ _ := J'
      _ = (34*Real.exp 1*Hconst)*((M:ℝ)*((N:ℝ)+2)^3*gramExponent L N) := by dsimp [B]; ring
      _ ≤ _ := by simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left EX CE
  refine (add_le_add (add_le_add hEI hET) EF).trans_eq ?_
  unfold fullGramConstant Hconst
  ring

#print axioms actual_periodized_gram_power
end
end LLLCharge
