import SKPankovContactGammaUpper
import Mathlib.Analysis.Convex.Deriv

/-!
The reverse rate at the actual §3 proof endpoint. The jump of the first
derivative on [0,K√τ] is obtained from two secants of the same concave
magnetization. Cauchy–Schwarz proves the actual local Lebesgue B² energy,
the density floor transfers it to the full weighted moment, and the contact
identity then gives the lower rate. No assertion of a limiting slope.
-/

noncomputable section
open Set MeasureTheory
open scoped Interval

namespace SKPankovContact

/-- The direct lower estimate before the density floor is introduced. At the
origin concavity compares A(0) to the secant at s; at Ks the opposite
concavity inequality gives the derivative upper bound 1/(Ks). -/
theorem actual_curvature_energy_ge_from_two_secants
    (s K b : ℝ) (m A B : ℝ → ℝ) (hs : 0 < s) (hb : 0 < b)
    (hK : 2 / b ≤ K) (hm₀ : m 0 = 0) (hmOne : ∀ x, m x ≤ 1)
    (hmAt : b ≤ m s) (hConc : ConcaveOn ℝ (Ici 0) m) (hB : Continuous B)
    (hDeriv : ∀ x, HasDerivAt m (A x) x) (hDerivA : ∀ x, HasDerivAt A (B x) x) :
    (b / (2 * s)) ^ 2 ≤ (K * s) * (∫ x in (0 : ℝ)..(K * s), B x ^ 2) := by
  have hKpos : 0 < K := (div_pos zero_lt_two hb).trans_le hK
  have hEnd : 0 < K * s := mul_pos hKpos hs
  have hx0 : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.mpr le_rfl
  have hA0 : b / s ≤ A 0 := by
    have hSlope := hConc.slope_le_of_hasDerivAt hx0 (show s ∈ Ici (0 : ℝ) from hs.le) hs
      (hDeriv 0)
    simp only [slope_def_field, hm₀, sub_zero] at hSlope
    exact (div_le_div_of_nonneg_right hmAt hs.le).trans hSlope
  have hAEnd : A (K * s) ≤ 1 / (K * s) := by
    have hSlope := hConc.le_slope_of_hasDerivAt hx0
      (show K * s ∈ Ici (0 : ℝ) from hEnd.le) hEnd (hDeriv (K * s))
    simp only [slope_def_field, hm₀, sub_zero] at hSlope
    exact hSlope.trans (div_le_div_of_nonneg_right (hmOne (K * s)) hEnd.le)
  have hKb : 2 ≤ K * b := (div_le_iff₀ hb).1 hK
  have hInv : 1 / (K * s) ≤ b / (2 * s) := by
    apply (div_le_div_iff₀ hEnd (mul_pos zero_lt_two hs)).2
    calc
      (1 : ℝ) * (2 * s) = 2 * s := one_mul _
      _ ≤ (K * b) * s := mul_le_mul_of_nonneg_right hKb hs.le
      _ = b * (K * s) := by ring
  have hDouble : b / s = 2 * (b / (2 * s)) := by field_simp [hs.ne'] <;> ring
  have hGap : b / (2 * s) ≤ A 0 - A (K * s) := by
    linarith [hA0, hAEnd.trans hInv, hDouble]
  calc
    _ ≤ (A 0 - A (K * s)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (div_nonneg hb.le (by positivity)) hGap 2
    _ = (A (K * s) - A 0) ^ (2 : ℕ) := by ring
    _ ≤ _ := by simpa only [sub_zero] using (interval_energy_ge_of_derivative_jump A B hEnd hB hDerivA)

/-- Original §3 lower rate, with an explicit constant for the stated
central density floor, heat-barrier value b, and derivative envelope L/s.
Here s=√(1-t). Both moments are genuine integrals against p, and the
B² lower bound is proved by the local curvature argument rather than assumed. -/
theorem gamma_times_scale_lower_from_curvature_contact
    (s G K b c L : ℝ) (p m A B : ℝ → ℝ)
    (hs : 0 < s) (hG : 0 ≤ G) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L)
    (hK : 2 / b ≤ K) (hp : ∀ x, 0 ≤ p x)
    (hpCore : ∀ x ∈ Icc 0 (K * s), c * s ≤ p x)
    (hm₀ : m 0 = 0) (hmOne : ∀ x, m x ≤ 1) (hmAt : b ≤ m s)
    (hConc : ConcaveOn ℝ (Ici 0) m) (hB : Continuous B)
    (hDeriv : ∀ x, HasDerivAt m (A x) x) (hDerivA : ∀ x, HasDerivAt A (B x) x)
    (hAupper : ∀ x, A x ≤ L / s)
    (hA2 : Integrable (fun x => p x * A x ^ 2))
    (hA3 : Integrable (fun x => p x * A x ^ 3))
    (hB2 : Integrable (fun x => p x * B x ^ 2))
    (hContactA2 : (∫ x : ℝ, p x * A x ^ 2) = 1)
    (hContactB2 : (∫ x : ℝ, p x * B x ^ 2) = 2 * G * (∫ x : ℝ, p x * A x ^ 3)) :
    c * b ^ 2 / (8 * K * L) ≤ G * s := by
  have hKpos : 0 < K := (div_pos zero_lt_two hb).trans_le hK
  have hKend : 0 < K * s := mul_pos hKpos hs
  let q : ℝ := c * s
  have hq : 0 < q := mul_pos hc hs
  let I : ℝ := ∫ x in (0 : ℝ)..(K * s), B x ^ 2
  let M₃ : ℝ := ∫ x : ℝ, p x * A x ^ 3
  let W₂ : ℝ := ∫ x : ℝ, p x * B x ^ 2
  have hLowI : (b / (2 * s)) ^ 2 ≤ (K * s) * I :=
    actual_curvature_energy_ge_from_two_secants s K b m A B hs hb hK hm₀ hmOne hmAt
      hConc hB hDeriv hDerivA
  have hLowW : q * I ≤ W₂ :=
    weighted_energy_ge_on_interval p B hKend.le hB hp hpCore hB2
  have hUpM₃ : M₃ ≤ L / s := by
    have hDom : Integrable (fun x => (L / s) * (p x * A x ^ 2)) := hA2.const_mul _
    calc
      _ ≤ ∫ x : ℝ, (L / s) * (p x * A x ^ 2) := by
        apply integral_mono hA3 hDom
        intro x
        calc
          p x * A x ^ 3 = A x * (p x * A x ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hAupper x) (mul_nonneg (hp x) (sq_nonneg _))
      _ = _ := by rw [integral_const_mul, hContactA2, mul_one]
  have hUpW : W₂ ≤ 2 * G * (L / s) := by
    change (∫ x : ℝ, p x * B x ^ 2) ≤ _
    rw [hContactB2]
    exact mul_le_mul_of_nonneg_left hUpM₃ (mul_nonneg zero_le_two hG)
  have hMix : q * (b / (2 * s)) ^ 2 ≤ 2 * K * L * G := by
    calc
      _ ≤ q * ((K * s) * I) := mul_le_mul_of_nonneg_left hLowI hq.le
      _ = (K * s) * (q * I) := by ring
      _ ≤ (K * s) * W₂ := mul_le_mul_of_nonneg_left hLowW hKend.le
      _ ≤ (K * s) * (2 * G * (L / s)) := mul_le_mul_of_nonneg_left hUpW hKend.le
      _ = 2 * K * L * G := by field_simp [hs.ne'] <;> ring
  have hSimpl : q * (b / (2 * s)) ^ 2 = c * b ^ 2 / (4 * s) := by
    dsimp only [q]
    field_simp [hs.ne'] <;> ring
  rw [hSimpl] at hMix
  have hTimes := (div_le_iff₀ (show 0 < 4 * s by positivity)).1 hMix
  apply (div_le_iff₀ (show 0 < 8 * K * L by positivity)).2
  calc
    c * b ^ 2 ≤ (2 * K * L * G) * (4 * s) := hTimes
    _ = (G * s) * (8 * K * L) := by ring

end SKPankovContact

#print axioms SKPankovContact.actual_curvature_energy_ge_from_two_secants
#print axioms SKPankovContact.gamma_times_scale_lower_from_curvature_contact
