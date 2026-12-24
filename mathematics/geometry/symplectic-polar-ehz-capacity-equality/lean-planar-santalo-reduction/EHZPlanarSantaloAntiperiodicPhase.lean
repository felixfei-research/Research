import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

noncomputable section

open scoped NNReal

open MeasureTheory

namespace EHZQuarterTurn

/-- The exact scalar analytic input. Representatives of the derivative need
only agree a.e.; the equality conclusion concerns the original function. -/
def SharpScalarAntiperiodicWirtinger : Prop :=
  ∀ (f g : ℝ → ℝ), (∃ C : ℝ≥0, LipschitzWith C f) →
    (∀ t, f (t + Real.pi) = -f t) → Measurable g →
    (∃ D : ℝ, ∀ t, |g t| ≤ D) →
    (∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt f (g t) t) →
    let A := ∫ t in (0 : ℝ)..Real.pi, f t ^ 2
    let B := ∫ t in (0 : ℝ)..Real.pi, g t ^ 2
    A ≤ B ∧ (A = B → ∃ a b : ℝ, ∀ t, f t = a * Real.cos t + b * Real.sin t)

private theorem bounded_sq_interval (g : ℝ → ℝ) (hg : Measurable g)
    (D : ℝ) (hD : 0 ≤ D) (hb : ∀ t, |g t| ≤ D) (a b : ℝ) :
    IntervalIntegrable (fun t => g t ^ 2) volume a b := by
  rw [intervalIntegrable_iff]
  letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.uIoc a b)) :=
    isFiniteMeasure_restrict.mpr (by
      change (volume : Measure ℝ) (Set.Ioc (min a b) (max a b)) ≠ ⊤
      exact measure_Ioc_lt_top.ne)
  apply Integrable.of_bound (hg.pow_const 2).aestronglyMeasurable (D ^ 2)
  filter_upwards [] with t
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (g t))]
  simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg (g t)) (hb t) 2)

private theorem bounded_lipschitz_product {u v : ℝ → ℝ} {U V : ℝ≥0}
    (hu : LipschitzWith U u) (hv : LipschitzWith V v)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (huM : ∀ t, |u t| ≤ M) (hvN : ∀ t, |v t| ≤ N) :
    ∃ W : ℝ≥0, LipschitzWith W (fun t => u t * v t) := by
  refine ⟨⟨M * V + N * U, add_nonneg (mul_nonneg hM V.coe_nonneg)
    (mul_nonneg hN U.coe_nonneg)⟩, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  change dist (u x * v x) (u y * v y) ≤ (M * V + N * U) * dist x y
  simp only [Real.dist_eq] at *
  have hu' : |u x - u y| ≤ (U : ℝ) * |x - y| := by
    simpa only [Real.dist_eq] using hu.dist_le_mul x y
  have hv' : |v x - v y| ≤ (V : ℝ) * |x - y| := by
    simpa only [Real.dist_eq] using hv.dist_le_mul x y
  calc
    |u x * v x - u y * v y| =
        |u x * (v x - v y) + v y * (u x - u y)| := by congr 1 <;> ring
    _ ≤ |u x * (v x - v y)| + |v y * (u x - u y)| := abs_add_le _ _
    _ ≤ M * ((V : ℝ) * |x - y|) + N * ((U : ℝ) * |x - y|) := by
      simp only [abs_mul]
      exact add_le_add
        (mul_le_mul (huM x) hv' (abs_nonneg _) hM)
        (mul_le_mul (hvN y) hu' (abs_nonneg _) hN)
    _ = (M * V + N * U) * |x - y| := by ring

private theorem global_lipschitz_of_abs_hasDeriv {f g : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ t, |g t| ≤ D) :
    LipschitzWith (⟨D, hD⟩ : ℝ≥0) f := by
  refine lipschitzWith_of_nnnorm_deriv_le (fun t => (hf t).differentiableAt) ?_
  intro t
  apply NNReal.coe_le_coe.mp
  change ‖deriv f t‖ ≤ D
  rw [(hf t).deriv, Real.norm_eq_abs]
  exact hb t

/-- The nonsmooth angular Santaló comparison. No angular C¹ hypothesis and no
equality-through-smoothing step. The scalar Wirtinger input is explicit.
At exact equality the original positive profile is the support profile of
an invertible linear disk image, as recorded by its squared first harmonics. -/
theorem planar_santalo_antiperiodic_phase
    (hW : SharpScalarAntiperiodicWirtinger)
    (h dh : ℝ → ℝ) (L : ℝ≥0) (m M D : ℝ) (hm : 0 < m) (hD : 0 ≤ D)
    (hlower : ∀ t, m ≤ h t) (hupper : ∀ t, h t ≤ M)
    (hLip : LipschitzWith L h) (hPer : Function.Periodic h Real.pi)
    (hdm : Measurable dh) (hdb : ∀ t, |dh t| ≤ D)
    (hd : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt h (dh t) t) :
    let G := ∫ t in (0 : ℝ)..Real.pi, h t ^ 2 - dh t ^ 2
    let I := ∫ t in (0 : ℝ)..Real.pi, 1 / h t ^ 2
    G * I ≤ Real.pi ^ 2 ∧
    (G * I = Real.pi ^ 2 → ∃ a b c d : ℝ, ∀ t,
      h t ^ 2 = (a * Real.cos t + b * Real.sin t) ^ 2 +
        (c * Real.cos t + d * Real.sin t) ^ 2) := by
  let q : ℝ → ℝ := fun t => 1 / h t ^ 2
  let I : ℝ := ∫ t in (0 : ℝ)..Real.pi, q t
  have hpos (t : ℝ) : 0 < h t := hm.trans_le (hlower t)
  have hMn : 0 ≤ M := (hpos 0).le.trans (hupper 0)
  have habsh (t : ℝ) : |h t| ≤ M := by
    rw [abs_of_pos (hpos t)]
    exact hupper t
  have hqpos (t : ℝ) : 0 < q t := by
    exact div_pos zero_lt_one (pow_pos (hpos t) 2)
  have hqc : Continuous q := continuous_const.div (hLip.continuous.pow 2)
    (fun t => pow_ne_zero 2 (hpos t).ne')
  have hqInt (a b : ℝ) : IntervalIntegrable q volume a b :=
    hqc.intervalIntegrable a b
  have hI : 0 < I :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (hqInt 0 Real.pi) (fun t _ => hqpos t) Real.pi_pos
  let α : ℝ := Real.pi / I
  have hα : 0 < α := div_pos Real.pi_pos hI
  have halphaI : α * I = Real.pi := div_mul_cancel₀ _ hI.ne'
  let φ : ℝ → ℝ := fun t => α * ∫ s in (0 : ℝ)..t, q s
  have hφ (t : ℝ) : HasDerivAt φ (α * q t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hqInt 0 t)
      hqc.stronglyMeasurable.stronglyMeasurableAtFilter hqc.continuousAt).const_mul α
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr (fun t => (hφ t).continuousAt)
  have hqPer : Function.Periodic q Real.pi := by
    intro t
    dsimp [q]
    rw [hPer t]
  have hφPer (t : ℝ) : φ (t + Real.pi) = φ t + Real.pi := by
    have hstep : ∫ s in (0 : ℝ)..(t + Real.pi), q s =
        (∫ s in (0 : ℝ)..t, q s) + I := by
      simpa only [zero_add, I] using hqPer.intervalIntegral_add_eq_add 0 t hqInt
    change α * (∫ s in (0 : ℝ)..(t + Real.pi), q s) = _
    rw [hstep, mul_add, halphaI]
  let C : ℝ := α * (1 / m ^ 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hgBound (t : ℝ) : 0 ≤ α * q t ∧ α * q t ≤ C := by
    refine ⟨mul_nonneg hα.le (hqpos t).le, mul_le_mul_of_nonneg_left ?_ hα.le⟩
    exact div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < m ^ 2)
      (pow_le_pow_left₀ hm.le (hlower t) 2)
  let u : ℝ → ℝ := fun t => h t * Real.cos (φ t)
  let v : ℝ → ℝ := fun t => h t * Real.sin (φ t)
  let du : ℝ → ℝ := fun t => dh t * Real.cos (φ t) +
    h t * (-Real.sin (φ t) * (α * q t))
  let dv : ℝ → ℝ := fun t => dh t * Real.sin (φ t) +
    h t * (Real.cos (φ t) * (α * q t))
  have hcder (t : ℝ) :
      HasDerivAt (fun z => Real.cos (φ z)) (-Real.sin (φ t) * (α * q t)) t :=
    (Real.hasDerivAt_cos (φ t)).comp t (hφ t)
  have hsder (t : ℝ) :
      HasDerivAt (fun z => Real.sin (φ z)) (Real.cos (φ t) * (α * q t)) t :=
    (Real.hasDerivAt_sin (φ t)).comp t (hφ t)
  have hcB (t : ℝ) : |-Real.sin (φ t) * (α * q t)| ≤ C := by
    rw [abs_mul, abs_neg, abs_of_nonneg (hgBound t).1]
    exact (mul_le_of_le_one_left (hgBound t).1 (Real.abs_sin_le_one _)).trans
      (hgBound t).2
  have hsB (t : ℝ) : |Real.cos (φ t) * (α * q t)| ≤ C := by
    rw [abs_mul, abs_of_nonneg (hgBound t).1]
    exact (mul_le_of_le_one_left (hgBound t).1 (Real.abs_cos_le_one _)).trans
      (hgBound t).2
  have huLip : ∃ U : ℝ≥0, LipschitzWith U u :=
    bounded_lipschitz_product hLip (global_lipschitz_of_abs_hasDeriv hcder hC hcB)
      M 1 hMn zero_le_one habsh (fun t => Real.abs_cos_le_one _)
  have hvLip : ∃ U : ℝ≥0, LipschitzWith U v :=
    bounded_lipschitz_product hLip (global_lipschitz_of_abs_hasDeriv hsder hC hsB)
      M 1 hMn zero_le_one habsh (fun t => Real.abs_sin_le_one _)
  have huPer (t : ℝ) : u (t + Real.pi) = -u t := by
    dsimp only [u]
    rw [hPer t, hφPer t, Real.cos_add_pi, mul_neg]
  have hvPer (t : ℝ) : v (t + Real.pi) = -v t := by
    dsimp only [v]
    rw [hPer t, hφPer t, Real.sin_add_pi, mul_neg]
  have hdu : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt u (du t) t := by
    filter_upwards [hd] with t ht
    exact ht.mul (hcder t)
  have hdv : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt v (dv t) t := by
    filter_upwards [hd] with t ht
    exact ht.mul (hsder t)
  have hcm : Measurable (fun t => Real.cos (φ t)) :=
    (Real.continuous_cos.comp hφc).measurable
  have hsm : Measurable (fun t => Real.sin (φ t)) :=
    (Real.continuous_sin.comp hφc).measurable
  have hgm : Measurable (fun t => α * q t) := measurable_const.mul hqc.measurable
  have hdum : Measurable du :=
    (hdm.mul hcm).add (hLip.continuous.measurable.mul (hsm.neg.mul hgm))
  have hdvm : Measurable dv :=
    (hdm.mul hsm).add (hLip.continuous.measurable.mul (hcm.mul hgm))
  have hdux (t : ℝ) : |du t| ≤ D + M * C := by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    have hfirst : |dh t| * |Real.cos (φ t)| ≤ D := by
      calc
        _ ≤ |dh t| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
        _ ≤ D := by simpa only [mul_one] using hdb t
    have hc' : |-Real.sin (φ t)| * |α * q t| ≤ C := by
      rw [← abs_mul]
      exact hcB t
    exact add_le_add hfirst
      (by simpa only [mul_assoc,abs_mul] using mul_le_mul (habsh t) hc' (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hMn)
  have hdvx (t : ℝ) : |dv t| ≤ D + M * C := by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    have hfirst : |dh t| * |Real.sin (φ t)| ≤ D := by
      calc
        _ ≤ |dh t| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
        _ ≤ D := by simpa only [mul_one] using hdb t
    have hs' : |Real.cos (φ t)| * |α * q t| ≤ C := by
      rw [← abs_mul]
      exact hsB t
    exact add_le_add hfirst
      (by simpa only [mul_assoc,abs_mul] using mul_le_mul (habsh t) hs' (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hMn)
  obtain ⟨huW, huEq⟩ := hW u du huLip huPer hdum ⟨_, hdux⟩ hdu
  obtain ⟨hvW, hvEq⟩ := hW v dv hvLip hvPer hdvm ⟨_, hdvx⟩ hdv
  have huInt : IntervalIntegrable (fun t => u t ^ 2) volume 0 Real.pi :=
    (huLip.choose_spec.continuous.pow 2).intervalIntegrable _ _
  have hvInt : IntervalIntegrable (fun t => v t ^ 2) volume 0 Real.pi :=
    (hvLip.choose_spec.continuous.pow 2).intervalIntegrable _ _
  have hduInt := bounded_sq_interval du hdum (D + M * C)
    (add_nonneg hD (mul_nonneg hMn hC)) hdux 0 Real.pi
  have hdvInt := bounded_sq_interval dv hdvm (D + M * C)
    (add_nonneg hD (mul_nonneg hMn hC)) hdvx 0 Real.pi
  have hhInt : IntervalIntegrable (fun t => h t ^ 2) volume 0 Real.pi := (hLip.continuous.pow 2).intervalIntegrable 0 Real.pi
  have hdhInt := bounded_sq_interval dh hdm D hD hdb 0 Real.pi
  have hqScaledInt : IntervalIntegrable (fun t => α ^ 2 * q t) volume 0 Real.pi :=
    (continuous_const.mul hqc).intervalIntegrable _ _
  have hpt (t : ℝ) : u t ^ 2 + v t ^ 2 = h t ^ 2 := by
    calc
      _ = h t ^ 2 * (Real.sin (φ t) ^ 2 + Real.cos (φ t) ^ 2) := by dsimp [u, v]; ring
      _ = h t ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hdt (t : ℝ) : du t ^ 2 + dv t ^ 2 = dh t ^ 2 + α ^ 2 * q t := by
    calc
      _ = (dh t ^ 2 + (h t * (α * q t)) ^ 2) *
          (Real.sin (φ t) ^ 2 + Real.cos (φ t) ^ 2) := by dsimp [du, dv]; ring
      _ = dh t ^ 2 + α ^ 2 * q t := by
        rw [Real.sin_sq_add_cos_sq, mul_one]
        dsimp [q]
        field_simp [(hpos t).ne'] <;> ring
  let A : ℝ := ∫ t in (0 : ℝ)..Real.pi, h t ^ 2
  let B : ℝ := ∫ t in (0 : ℝ)..Real.pi, dh t ^ 2
  let G : ℝ := ∫ t in (0 : ℝ)..Real.pi, h t ^ 2 - dh t ^ 2
  have hG : G = A - B := intervalIntegral.integral_sub hhInt hdhInt
  have hsumU :
      (∫ t in (0 : ℝ)..Real.pi, u t ^ 2) + (∫ t in (0 : ℝ)..Real.pi, v t ^ 2) = A := by
    rw [← intervalIntegral.integral_add huInt hvInt]
    exact intervalIntegral.integral_congr (fun t _ => hpt t)
  have hsumD :
      (∫ t in (0 : ℝ)..Real.pi, du t ^ 2) + (∫ t in (0 : ℝ)..Real.pi, dv t ^ 2) =
        B + α ^ 2 * I := by
    rw [← intervalIntegral.integral_add hduInt hdvInt]
    have he : (∫ t in (0 : ℝ)..Real.pi, du t ^ 2 + dv t ^ 2) =
        ∫ t in (0 : ℝ)..Real.pi, dh t ^ 2 + α ^ 2 * q t :=
      intervalIntegral.integral_congr (fun t _ => hdt t)
    rw [he, intervalIntegral.integral_add hdhInt hqScaledInt,
      intervalIntegral.integral_const_mul]
  have hGl : G ≤ α ^ 2 * I := by
    rw [hG]
    linarith only [huW, hvW, hsumU, hsumD]
  have hnorm : (α ^ 2 * I) * I = Real.pi ^ 2 := by
    calc
      _ = (α * I) ^ 2 := by ring
      _ = _ := by rw [halphaI]
  change G * I ≤ Real.pi ^ 2 ∧ _
  refine ⟨(mul_le_mul_of_nonneg_right hGl hI.le).trans_eq hnorm, ?_⟩
  intro he
  have hGeq : G = α ^ 2 * I :=
    mul_right_cancel₀ hI.ne' (he.trans hnorm.symm)
  have huEq' : (∫ t in (0 : ℝ)..Real.pi, u t ^ 2) = (∫ t in (0 : ℝ)..Real.pi, du t ^ 2) := by
    linarith only [huW, hvW, hsumU, hsumD, hG, hGeq]
  have hvEq' : (∫ t in (0 : ℝ)..Real.pi, v t ^ 2) = (∫ t in (0 : ℝ)..Real.pi, dv t ^ 2) := by
    linarith only [huW, hvW, hsumU, hsumD, hG, hGeq]
  obtain ⟨a, b, hab⟩ := huEq huEq'
  obtain ⟨c, d, hcd⟩ := hvEq hvEq'
  refine ⟨a, b, c, d, fun t => ?_⟩
  rw [← hab t, ← hcd t]
  exact (hpt t).symm

#print axioms planar_santalo_antiperiodic_phase

end EHZQuarterTurn
