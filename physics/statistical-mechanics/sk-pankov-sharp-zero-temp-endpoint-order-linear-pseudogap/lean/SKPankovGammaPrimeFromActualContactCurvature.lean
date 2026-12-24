import SKPankovActualContactMomentsThreeFour

/-!
The final sharp gamma' scaling computation in §4. The two actual
OpenAI Corollary 6.4 identities are explicit inputs: the differentiated
contact identity and the fixed-time 1/1000 coercive inequality. The cubic
and quartic orders are obtained here from the same density, derivative,
and heat-scale jump, not posited. The remaining third derivative Gaussian
moment bound is an explicit input. No terminal slope is claimed.
-/

noncomputable section
open Set MeasureTheory

namespace SKPankovContact

/-- Homogeneous bookkeeping at s=√τ, with the two exact coefficients and
without presupposing positivity of the derivative. -/
theorem gamma_prime_scaled_of_contact_moment_bounds
    (s G Gp M3 M4 D2 AB2 gLo gHi a3Lo a3Hi a4Lo a4Hi dHi : ℝ)
    (hs : 0 < s) (hgLo : 0 < gLo) (ha3Lo : 0 < a3Lo) (ha3Hi : 0 < a3Hi)
    (ha4Lo : 0 < a4Lo)
    (hGlo : gLo ≤ G * s) (hGhi : G * s ≤ gHi)
    (hM3lo : a3Lo / s ≤ M3) (hM3hi : M3 ≤ a3Hi / s)
    (hM4lo : a4Lo / s ^ 2 ≤ M4) (hM4hi : M4 ≤ a4Hi / s ^ 2)
    (hDhi : D2 ≤ dHi / s ^ 4) (hAB : 0 ≤ AB2)
    (hIdentity : 2 * Gp * M3 = D2 - 12 * G * AB2 + 6 * G ^ 2 * M4)
    (hCoercive : G ^ 2 * M4 / 1000 ≤ 2 * Gp * M3) :
    gLo ^ 2 * a4Lo / (2000 * a3Hi) ≤ Gp * s ^ 3 ∧
      Gp * s ^ 3 ≤ (dHi + 6 * gHi ^ 2 * a4Hi) / (2 * a3Lo) := by
  let X : ℝ := G * s
  let Y : ℝ := Gp * s ^ 3
  let P3 : ℝ := M3 * s
  let P4 : ℝ := M4 * s ^ 2
  let PD : ℝ := D2 * s ^ 4
  have hXpos : 0 < X := hgLo.trans_le hGlo
  have hGpos : 0 < G := by
    by_contra! h
    exact (not_le_of_gt hXpos) (mul_nonpos_of_nonpos_of_nonneg h hs.le)
  have hP3lo : a3Lo ≤ P3 := (div_le_iff₀ hs).1 hM3lo
  have hP3hi : P3 ≤ a3Hi := (le_div_iff₀ hs).1 hM3hi
  have hP4lo : a4Lo ≤ P4 := (div_le_iff₀ (pow_pos hs _)).1 hM4lo
  have hP4hi : P4 ≤ a4Hi := (le_div_iff₀ (pow_pos hs _)).1 hM4hi
  have hPDhi : PD ≤ dHi := (le_div_iff₀ (pow_pos hs _)).1 hDhi
  have hP3pos : 0 < P3 := ha3Lo.trans_le hP3lo
  have hP4pos : 0 < P4 := ha4Lo.trans_le hP4lo
  have hCo : X ^ 2 * P4 / 1000 ≤ 2 * Y * P3 := by
    calc
      _ = (G ^ 2 * M4 / 1000) * s ^ 4 := by dsimp only [X, P4]; ring
      _ ≤ (2 * Gp * M3) * s ^ 4 := mul_le_mul_of_nonneg_right hCoercive (pow_nonneg hs.le _)
      _ = _ := by dsimp only [Y, P3]; ring
  have hYpos : 0 < Y := by
    by_contra! h
    have hR : 2 * Y * P3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos zero_le_two h) hP3pos.le
    have hL : 0 < X ^ 2 * P4 / 1000 := by positivity
    exact (not_le_of_gt hL) (hCo.trans hR)
  have hCoreBound : 2 * Gp * M3 ≤ D2 + 6 * G ^ 2 * M4 := by
    rw [hIdentity]
    have hNeg : 0 ≤ 12 * G * AB2 := by positivity
    linarith
  have hUpper : 2 * Y * P3 ≤ PD + 6 * X ^ 2 * P4 := by
    calc
      _ = (2 * Gp * M3) * s ^ 4 := by dsimp only [Y, P3]; ring
      _ ≤ (D2 + 6 * G ^ 2 * M4) * s ^ 4 :=
        mul_le_mul_of_nonneg_right hCoreBound (pow_nonneg hs.le _)
      _ = _ := by dsimp only [X, P4, PD]; ring
  constructor
  · have hh : gLo ^ 2 * a4Lo / 1000 ≤ 2 * Y * a3Hi := by
      calc
        _ ≤ X ^ 2 * P4 / 1000 := div_le_div_of_nonneg_right
          (mul_le_mul (pow_le_pow_left₀ hgLo.le hGlo 2) hP4lo ha4Lo.le (sq_nonneg _))
          (by norm_num)
        _ ≤ 2 * Y * P3 := hCo
        _ ≤ 2 * Y * a3Hi := mul_le_mul_of_nonneg_left hP3hi (by positivity)
    change gLo ^ 2 * a4Lo / (2000 * a3Hi) ≤ Y
    apply (div_le_iff₀ (show 0 < 2000 * a3Hi by positivity)).2
    calc
      gLo ^ 2 * a4Lo = 1000 * (gLo ^ 2 * a4Lo / 1000) := by ring
      _ ≤ 1000 * (2 * Y * a3Hi) := mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = _ := by ring
  · have hA4hi : X ^ 2 * P4 ≤ gHi ^ 2 * a4Hi :=
      mul_le_mul (pow_le_pow_left₀ hXpos.le hGhi 2) hP4hi hP4pos.le (sq_nonneg _)
    change Y ≤ (dHi + 6 * gHi ^ 2 * a4Hi) / (2 * a3Lo)
    apply (le_div_iff₀ (show 0 < 2 * a3Lo by positivity)).2
    calc
      Y * (2 * a3Lo) = 2 * Y * a3Lo := by ring
      _ ≤ 2 * Y * P3 := mul_le_mul_of_nonneg_left hP3lo (by positivity)
      _ ≤ PD + 6 * X ^ 2 * P4 := hUpper
      _ = PD + 6 * (X ^ 2 * P4) := by ring
      _ ≤ dHi + 6 * (gHi ^ 2 * a4Hi) :=
        add_le_add hPDhi (mul_le_mul_of_nonneg_left hA4hi (by norm_num))
      _ = _ := by ring

/-- Sharp gamma' order for the literal physical weighted moments, after
applying the original center and gamma orders. The Gaussian third-derivative
moment bound and the two cited contact curvature laws remain inputs. -/
theorem gamma_prime_times_scale_cube_from_original_moment_inputs
    (s G Gp gLo gHi b c L dHi : ℝ) (p m A B D : ℝ → ℝ)
    (hs : 0 < s) (hgLo : 0 < gLo) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L)
    (hGlo : gLo ≤ G * s) (hGhi : G * s ≤ gHi)
    (hp : ∀ x, 0 ≤ p x) (hpCore : ∀ x ∈ Icc 0 s, c * s ≤ p x)
    (hm₀ : m 0 = 0) (hHeat : b ≤ m s)
    (hA : Continuous A) (hApos : ∀ x, 0 ≤ A x) (hAhi : ∀ x, A x ≤ L / s)
    (hDerivative : ∀ x, HasDerivAt m (A x) x)
    (hI2 : Integrable (fun x => p x * A x ^ 2)) (hI3 : Integrable (fun x => p x * A x ^ 3))
    (hI4 : Integrable (fun x => p x * A x ^ 4))
    (hContact : (∫ x : ℝ, p x * A x ^ 2) = 1)
    (hGaussianMoment : (∫ x : ℝ, p x * D x ^ 2) ≤ dHi / s ^ 4)
    (hIdentity : 2 * Gp * (∫ x : ℝ, p x * A x ^ 3) =
      (∫ x : ℝ, p x * D x ^ 2) - 12 * G * (∫ x : ℝ, p x * (A x * B x ^ 2)) +
        6 * G ^ 2 * (∫ x : ℝ, p x * A x ^ 4))
    (hCoercive : G ^ 2 * (∫ x : ℝ, p x * A x ^ 4) / 1000 ≤
      2 * Gp * (∫ x : ℝ, p x * A x ^ 3)) :
    gLo ^ 2 * (c * b ^ 4) / (2000 * L) ≤ Gp * s ^ 3 ∧
      Gp * s ^ 3 ≤ (dHi + 6 * gHi ^ 2 * L ^ 2) / (2 * (c * b ^ 3)) := by
  obtain ⟨h3lo, h3hi, h4lo, h4hi⟩ :=
    actual_contact_moment_orders_three_four s b c L p m A hs hb hc hL hp hpCore hm₀ hHeat
      hA hApos hAhi hDerivative hI2 hI3 hI4 hContact
  have hAB : 0 ≤ ∫ x : ℝ, p x * (A x * B x ^ 2) :=
    MeasureTheory.integral_nonneg (fun x => mul_nonneg (hp x) (mul_nonneg (hApos x) (sq_nonneg _)))
  apply gamma_prime_scaled_of_contact_moment_bounds s G Gp
    (∫ x : ℝ, p x * A x ^ 3) (∫ x : ℝ, p x * A x ^ 4)
    (∫ x : ℝ, p x * D x ^ 2) (∫ x : ℝ, p x * (A x * B x ^ 2))
    gLo gHi (c * b ^ 3) L (c * b ^ 4) (L ^ 2) dHi hs hgLo (by positivity) hL (by positivity)
    hGlo hGhi h3lo h3hi h4lo _ hGaussianMoment hAB hIdentity hCoercive
  simpa only [div_pow] using h4hi

end SKPankovContact

#print axioms SKPankovContact.gamma_prime_times_scale_cube_from_original_moment_inputs
