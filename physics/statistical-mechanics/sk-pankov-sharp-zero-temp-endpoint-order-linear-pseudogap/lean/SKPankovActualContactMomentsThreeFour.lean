import SKPankovContactGammaUpper

/-!
The actual cubic and quartic weighted moments in §4 of the zero-temperature
SK–Pankov manuscript. The lower bound uses the heat-scale jump of m and
a directly proved polynomial tangent inequality on [0,s], where s=√τ.
The upper bound uses the exact quadratic contact moment and the analytic
A-envelope. No cubic or quartic a priori moment order is assumed.
-/

noncomputable section
open Set MeasureTheory
open scoped Interval

namespace SKPankovContact

private theorem power_tangent_three_four {k : ℕ} (hk : k = 3 ∨ k = 4)
    {x d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) :
    (k : ℝ) * d ^ (k - 1) * x - ((k : ℝ) - 1) * d ^ k ≤ x ^ k := by
  rcases hk with rfl | rfl
  · norm_num
    have h : 0 ≤ (x - d) ^ 2 * (x + 2 * d) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    nlinarith only [h]
  · norm_num
    have h : 0 ≤ (x - d) ^ 2 * (x ^ 2 + 2 * x * d + 3 * d ^ 2) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    nlinarith only [h]

private theorem interval_power_moment_from_first_int
    (A : ℝ → ℝ) {s b : ℝ} {k : ℕ} (hk : k = 3 ∨ k = 4)
    (hs : 0 < s) (hb : 0 < b) (hA : Continuous A) (hApos : ∀ x, 0 ≤ A x)
    (hMass : b ≤ ∫ x in (0 : ℝ)..s, A x) :
    (b / s) ^ k * s ≤ ∫ x in (0 : ℝ)..s, A x ^ k := by
  let d : ℝ := b / s
  have hd : 0 ≤ d := div_nonneg hb.le hs.le
  have hds : d * s = b := div_mul_cancel₀ b hs.ne'
  let U : ℝ := (k : ℝ) * d ^ (k - 1)
  let V : ℝ := ((k : ℝ) - 1) * d ^ k
  have hUn : 0 ≤ U := mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hd _)
  have hIA : IntervalIntegrable A volume 0 s := hA.intervalIntegrable 0 s
  have hIUA : IntervalIntegrable (fun x => U * A x) volume 0 s := hIA.const_mul U
  have hIV : IntervalIntegrable (fun _ : ℝ => V) volume 0 s := intervalIntegrable_const
  have hP : (∫ x in (0 : ℝ)..s, U * A x - V) ≤ ∫ x in (0 : ℝ)..s, A x ^ k :=
    intervalIntegral.integral_mono_on hs.le (hIUA.sub hIV) ((hA.pow k).intervalIntegrable 0 s)
      (fun x _ => power_tangent_three_four hk (hApos x) hd)
  rw [intervalIntegral.integral_sub hIUA hIV, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hP
  have hT : U * b - s * V = d ^ k * s := by
    calc
      _ = U * (d * s) - s * V := by rw [hds]
      _ = _ := by
        dsimp only [U, V]
        rcases hk with rfl | rfl <;> norm_num <;> ring
  change d ^ k * s ≤ _
  rw [← hT]
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left hMass hUn) _).trans hP

private theorem weighted_power_moment_ge_on_heat_core
    (p A : ℝ → ℝ) {s b c : ℝ} {k : ℕ} (hk : k = 3 ∨ k = 4)
    (hs : 0 < s) (hb : 0 < b) (hc : 0 < c) (hp : ∀ x, 0 ≤ p x)
    (hpCore : ∀ x ∈ Icc 0 s, c * s ≤ p x) (hA : Continuous A) (hApos : ∀ x, 0 ≤ A x)
    (hMass : b ≤ ∫ x in (0 : ℝ)..s, A x)
    (hIntegrable : Integrable (fun x => p x * A x ^ k)) :
    (c * s) * ((b / s) ^ k * s) ≤ ∫ x : ℝ, p x * A x ^ k := by
  let q : ℝ := c * s
  have hq : 0 ≤ q := mul_nonneg hc.le hs.le
  have hScale : IntervalIntegrable (fun x => q * A x ^ k) volume 0 s :=
    ((hA.pow k).intervalIntegrable 0 s).const_mul q
  calc
    _ ≤ q * (∫ x in (0 : ℝ)..s, A x ^ k) :=
      mul_le_mul_of_nonneg_left (interval_power_moment_from_first_int A hk hs hb hA hApos hMass) hq
    _ = ∫ x in (0 : ℝ)..s, q * A x ^ k := (intervalIntegral.integral_const_mul q _).symm
    _ ≤ ∫ x in (0 : ℝ)..s, p x * A x ^ k :=
      intervalIntegral.integral_mono_on hs.le hScale hIntegrable.intervalIntegrable
        (fun x hx => mul_le_mul_of_nonneg_right (hpCore x hx) (pow_nonneg (hApos x) _))
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le hs.le]
      exact setIntegral_le_integral hIntegrable
        (Filter.Eventually.of_forall fun x => mul_nonneg (hp x) (pow_nonneg (hApos x) _))

/-- The true scale powers of the cubic and quartic contact moments. -/
theorem actual_contact_moment_orders_three_four
    (s b c L : ℝ) (p m A : ℝ → ℝ)
    (hs : 0 < s) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L)
    (hp : ∀ x, 0 ≤ p x) (hpCore : ∀ x ∈ Icc 0 s, c * s ≤ p x)
    (hm₀ : m 0 = 0) (hHeat : b ≤ m s)
    (hA : Continuous A) (hApos : ∀ x, 0 ≤ A x) (hAhi : ∀ x, A x ≤ L / s)
    (hDerivative : ∀ x, HasDerivAt m (A x) x)
    (h2 : Integrable (fun x => p x * A x ^ 2)) (h3 : Integrable (fun x => p x * A x ^ 3))
    (h4 : Integrable (fun x => p x * A x ^ 4))
    (hContact : (∫ x : ℝ, p x * A x ^ 2) = 1) :
    c * b ^ 3 / s ≤ (∫ x : ℝ, p x * A x ^ 3) ∧ (∫ x : ℝ, p x * A x ^ 3) ≤ L / s ∧
      c * b ^ 4 / s ^ 2 ≤ (∫ x : ℝ, p x * A x ^ 4) ∧ (∫ x : ℝ, p x * A x ^ 4) ≤ (L / s) ^ 2 := by
  have hFTC : (∫ x in (0 : ℝ)..s, A x) = m s - m 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hDerivative x)
      (hA.intervalIntegrable 0 s)
  have hMass : b ≤ ∫ x in (0 : ℝ)..s, A x := by simpa only [hFTC, hm₀, sub_zero] using hHeat
  have hL3 := weighted_power_moment_ge_on_heat_core p A (k := 3) (Or.inl rfl)
    hs hb hc hp hpCore hA hApos hMass h3
  have hL4 := weighted_power_moment_ge_on_heat_core p A (k := 4) (Or.inr rfl)
    hs hb hc hp hpCore hA hApos hMass h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      _ = (c * s) * ((b / s) ^ (3 : ℕ) * s) := by field_simp [hs.ne'] <;> ring
      _ ≤ _ := hL3
  · have hDom := h2.const_mul (L / s)
    calc
      _ ≤ ∫ x : ℝ, (L / s) * (p x * A x ^ 2) := by
        refine integral_mono h3 hDom (fun x => ?_)
        calc
          p x * A x ^ (3 : ℕ) = A x * (p x * A x ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hAhi x) (mul_nonneg (hp x) (sq_nonneg _))
      _ = _ := by rw [integral_const_mul, hContact, mul_one]
  · calc
      _ = (c * s) * ((b / s) ^ (4 : ℕ) * s) := by field_simp [hs.ne'] <;> ring
      _ ≤ _ := hL4
  · have hDom := h2.const_mul ((L / s) ^ (2 : ℕ))
    calc
      _ ≤ ∫ x : ℝ, (L / s) ^ 2 * (p x * A x ^ 2) := by
        refine integral_mono h4 hDom (fun x => ?_)
        calc
          p x * A x ^ (4 : ℕ) = A x ^ 2 * (p x * A x ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (hApos x) (hAhi x) 2) (mul_nonneg (hp x) (sq_nonneg _))
      _ = _ := by rw [integral_const_mul, hContact, mul_one]

end SKPankovContact

#print axioms SKPankovContact.actual_contact_moment_orders_three_four
