import IwaniecActualHilbertEnvelope
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Literal equation (3.3): two cases, exact compatible div-curl pairings,
and the actual Bochner integral of the envelope. The geometric contact and
angle from section 2 enter as explicit input, not as an assumed envelope. -/
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace IwaniecMartin
variable {E Q : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Q]

theorem envelope_large_mean (μ : Measure Q) [IsProbabilityMeasure μ] (R : ℝ) (hR : 0 ≤ R)
    (X Y : Q → E) (a b : E) (hm : (∫ q, X q + Y q ∂μ)=a+b)
    (hu : R ≤ u a b)
    (hs : Integrable (fun q => ‖X q+Y q‖) μ)
    (hL : Integrable (fun q => L R (X q) (Y q)) μ) :
    L R a b ≤ ∫ q, L R (X q) (Y q) ∂μ := by
  have hmean := norm_integral_le_integral_norm (μ := μ) (fun q => X q+Y q)
  rw [hm] at hmean
  have hF : Integrable (fun q => F R (X q) (Y q)) μ := by
    unfold F s
    exact (hs.const_mul R).sub (integrable_const _)
  have hInt := integral_mono_ae hF hL (Filter.Eventually.of_forall (fun q => L_ge_F R (X q) (Y q)))
  have hfl : (∫ q, F R (X q) (Y q) ∂μ) = R*(∫ q, ‖X q+Y q‖ ∂μ)-R^2 := by
    unfold F s
    rw [integral_sub (hs.const_mul R) (integrable_const _), integral_const_mul, integral_const]
    simp
  have hEq : L R a b = F R a b := by
    unfold L
    split_ifs with ha
    · have hr := le_antisymm hu ha
      have hf := factor R a b
      rw [hr, sub_self, neg_zero, zero_mul] at hf
      rw [hr]
      linarith
    · rfl
  rw [hfl] at hInt
  rw [hEq]
  unfold F s
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left hmean hR) _).trans hInt

theorem envelope_small_mean (μ : Measure Q) (R : ℝ) (hR : 0 ≤ R)
    (X Y Z : Q → E) (a b : E) (hu : u a b ≤ R)
    (hContact : ∀ᵐ q ∂μ, candidate R (X q) (Z q))
    (hAngle : 0 ≤ ∫ q, ⟪Z q,X q-Z q⟫ ∂μ)
    (hDC : (∫ q, ⟪Z q,Y q⟫ ∂μ)=D a b)
    (hZY : Integrable (fun q => ⟪Z q,Y q⟫) μ)
    (hZXZ : Integrable (fun q => ⟪Z q,X q-Z q⟫) μ)
    (hL : Integrable (fun q => L R (X q) (Y q)) μ) :
    L R a b ≤ ∫ q, L R (X q) (Y q) ∂μ := by
  have hpay : ∀ q, payoff (X q) (Y q) (Z q) = ⟪Z q,Y q⟫ + ⟪Z q,X q-Z q⟫ := by
    intro q
    unfold payoff
    rw [inner_add_right, inner_sub_right, real_inner_self_eq_norm_sq]
    ring
  have hpayInt : Integrable (fun q => payoff (X q) (Y q) (Z q)) μ := by
    simp_rw [hpay]
    exact hZY.add hZXZ
  have hh : ∀ᵐ q ∂μ, payoff (X q) (Y q) (Z q) ≤ L R (X q) (Y q) :=
    hContact.mono (fun q hq => allowed_payoff_le R hR (X q) (Y q) (Z q) hq)
  have hInt := integral_mono_ae hpayInt hL hh
  simp_rw [hpay] at hInt
  rw [integral_add hZY hZXZ,hDC] at hInt
  rw [L,if_pos hu]
  linarith

theorem literal_divcurl_envelope (μ : Measure Q) [IsProbabilityMeasure μ]
    (R : ℝ) (hR : 0 ≤ R) (X Y : Q → E) (a b : E)
    (hm : (∫ q, X q+Y q ∂μ)=a+b)
    (hs : Integrable (fun q => ‖X q+Y q‖) μ)
    (hL : Integrable (fun q => L R (X q) (Y q)) μ)
    (hProjection : u a b < R → ∃ Z : Q → E,
      (∀ᵐ q ∂μ, candidate R (X q) (Z q)) ∧
      (0 ≤ ∫ q, ⟪Z q,X q-Z q⟫ ∂μ) ∧
      ((∫ q, ⟪Z q,Y q⟫ ∂μ)= D a b) ∧
      Integrable (fun q => ⟪Z q,Y q⟫) μ ∧
      Integrable (fun q => ⟪Z q,X q-Z q⟫) μ) :
    L R a b ≤ ∫ q, L R (X q) (Y q) ∂μ := by
  by_cases h : R ≤ u a b
  · exact envelope_large_mean μ R hR X Y a b hm h hs hL
  · have hu : u a b < R := lt_of_not_ge h
    obtain ⟨Z,hC,hA,hD,hI,hJ⟩ := hProjection hu
    exact envelope_small_mean μ R hR X Y Z a b hu.le hC hA hD hI hJ hL

#print axioms IwaniecMartin.envelope_large_mean
#print axioms IwaniecMartin.envelope_small_mean
#print axioms IwaniecMartin.literal_divcurl_envelope
end IwaniecMartin
