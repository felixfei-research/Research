import CriticalRange.HLYLiteralOriginalFBMRawUpper
import CriticalRange.HLYLiteralOriginalFBMRawLowerNumeric
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set MeasureTheory Filter
open scoped ENNReal

namespace CriticalRange
namespace HLYGammaZeroTail
noncomputable section

/-- Paley–Zygmund in a form that avoids dividing random variables or
taking differences of possibly infinite expectations. -/
theorem anchored_paley_zygmund {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ≥0∞) (hY : Measurable Y) {A T B : ℝ≥0∞}
    (hT : T ≠ ∞) (hBpos : B ≠ 0) (hB : B ≠ ∞)
    (hMean : A+T ≤ ∫⁻ ω, Y ω ∂P) (hMoment : (∫⁻ ω, Y ω ^ 2 ∂P) ≤ B) :
    A^2/B ≤ P {ω | T ≤ Y ω} := by
  let S : Set Ω := {ω | T ≤ Y ω}
  have hS : MeasurableSet S := measurableSet_le measurable_const hY
  let I : Ω → ℝ≥0∞ := S.indicator (fun _ => 1)
  have hI : Measurable I := measurable_const.indicator hS
  have hOutside : (∫⁻ ω in Sᶜ, Y ω ∂P) ≤ T := by
    calc
      _ ≤ ∫⁻ _ in Sᶜ, T ∂P := by
        apply setLIntegral_mono_ae' hS.compl
        exact Eventually.of_forall (fun ω hω => le_of_not_ge hω)
      _ = T * P Sᶜ := setLIntegral_const _ _
      _ ≤ T*1 := mul_le_mul_left' prob_le_one _
      _ = T := mul_one _
  have hLower : A ≤ ∫⁻ ω in S, Y ω ∂P := by
    apply ENNReal.le_of_add_le_add_right hT
    calc
      _ ≤ ∫⁻ ω, Y ω ∂P := hMean
      _ = (∫⁻ ω in S, Y ω ∂P) + (∫⁻ ω in Sᶜ, Y ω ∂P) :=
        (lintegral_add_compl _ hS).symm
      _ ≤ _ := add_le_add_left hOutside _
  have hprod : Y*I = S.indicator Y := by
    funext ω
    by_cases hω : ω ∈ S <;> simp [I, hω]
  have hIi : (fun ω => I ω ^ 2) = I := by
    funext ω
    by_cases hω : ω ∈ S <;> simp [I, hω]
  have hIint : (∫⁻ ω, I ω ∂P) = P S := lintegral_indicator_one hS
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
    hY.aemeasurable hI.aemeasurable
  simp only [ENNReal.rpow_two] at hH
  rw [hprod, lintegral_indicator hS, hIi,hIint] at hH
  have hU : A ≤ B^(1/(2:ℝ))*(P S)^(1/(2:ℝ)) :=
    hLower.trans (hH.trans (mul_le_mul_right'
      (ENNReal.rpow_le_rpow hMoment (by norm_num)) _))
  have hs (z : ℝ≥0∞) : (z^(1/(2:ℝ)))^2 = z := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  exact (ENNReal.div_le_iff hBpos hB).2 (calc
    _ ≤ (B^(1/(2:ℝ))*(P S)^(1/(2:ℝ)))^2 := pow_le_pow_left' hU _
    _ = (P S)*B := by simp only [mul_pow, hs, mul_comm])

theorem half_raw_moment_le {U : ℝ} {m : ℕ} (hU : 0 ≤ U) (hm : 1 ≤ m) :
    (U/2)^m ≤ U^m/2 := by
  rw [div_pow]
  apply div_le_div_of_nonneg_left (pow_nonneg hU _) (by norm_num)
  simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hm

theorem original_law_occupation_measurable
    {Ω : Type*} [MeasurableSpace Ω] {N d : ℕ}
    (x : Ω × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable x)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) [SFinite ν]
    (t : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    Measurable (hlyLiteralAnchoredOccupation ν (fun ω z => x (ω,z)) t r) := by
  let S := {q : Ω × EuclideanSpace ℝ (Fin N) | ‖x q - x (q.1,t)‖ ≤ r}
  have ht : Measurable (fun q : Ω × EuclideanSpace ℝ (Fin N) => x (q.1,t)) :=
    hx.comp (measurable_fst.prodMk measurable_const)
  have hS : MeasurableSet S := measurableSet_le (hx.sub ht).norm measurable_const
  exact measurable_measure_prodMk_left hS

/-- Original isotropic fBM, not a modeled list of independent points:
join the existing raw upper and lower occupation moments, including the
open/closed aperture bridge, to obtain the finite-scale lower tail in
the gamma-zero HLY argument. The lower probability and its threshold
are explicit. This does not assume a good-scale event or cover. -/
theorem hly_original_fbm_raw_aperture_lower_tail
    {Ω : Type} [MeasurableSpace Ω] {N d : ℕ} (hN : 0 < N) (hd : 0 < d)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable x) {H : ℝ} (hH : 0 < H) (hH₁ : H < 1)
    (hDim : H*(d:ℝ)=(N:ℝ)) (law : IsLiteralIsotropicFBMFiniteLaw P x H) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ {β L : ℝ}, β < 1/H →
      ∀ (t : EuclideanSpace ℝ (Fin N)) (p : ℕ),
        4*(2:ℝ)^p*Real.log 8 ≤ (1/H-β)*L →
        let m : ℕ := 2^p
        let g := (1/H-β)*L
        let r := Real.exp (-L)
        let X := hlyLiteralAnchoredOccupation
          ((volume : Measure (EuclideanSpace ℝ (Fin N))).restrict (Metric.ball t (r^β)))
          (fun ω z => x (ω,z)) t r
        ENNReal.ofReal ((a/(2*b))^(2*m)/4) ≤
          P {ω | ENNReal.ofReal (a*(m:ℝ)*g*r^d/2) ≤ X ω} := by
  classical
  let V := EuclideanSpace ℝ (Fin N)
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  letI : Nontrivial V := inferInstance
  let μ : Measure V := volume
  let a := (hlyAddressHaarConstant μ/256) *
    (Real.exp (-(1:ℝ)/6)/(64*Real.pi*Real.sqrt (d:ℝ)))^d
  obtain ⟨b,hb,hUp⟩ := hly_literal_original_fbm_gamma_zero_raw_factorial_upper
    hN P x hx hH hH₁ hDim law
  have hκ : 0 < hlyAddressHaarConstant μ := by
    unfold hlyAddressHaarConstant
    rw [finrank_euclideanSpace_fin]
    exact mul_pos (by exact_mod_cast hN)
      (ENNReal.toReal_pos (Metric.measure_ball_pos μ (0 : V) zero_lt_one).ne' measure_ball_ne_top)
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have ha : 0 < a := by
    dsimp only [a]
    exact mul_pos (div_pos hκ (by norm_num))
      (pow_pos (div_pos (Real.exp_pos _) (mul_pos (mul_pos (by norm_num) Real.pi_pos)
         (Real.sqrt_pos.2 hdR))) d)
  refine ⟨a,b,ha,hb,?_⟩
  intro β L hβ t p hGate
  let m : ℕ := 2^p
  let g : ℝ := (1/H-β)*L
  let r : ℝ := Real.exp (-L)
  let X := hlyLiteralAnchoredOccupation (μ.restrict (Metric.ball t (r^β)))
    (fun ω z => x (ω,z)) t r
  let Xc := hlyLiteralAnchoredOccupation (μ.restrict (Metric.closedBall t (r^β)))
    (fun ω z => x (ω,z)) t r
  let Y : Ω → ℝ≥0∞ := fun ω => X ω ^ m
  let U := a*(m:ℝ)*g*r^d
  let B := 2*(m:ℝ)*b*g*r^d
  let Lhalf : ℝ := U^m/2
  have hlog : (1:ℝ) ≤ 4*Real.log 8 := by
    have h := Real.log_le_sub_one_of_pos (x := (8:ℝ)⁻¹) (by norm_num)
    rw [Real.log_inv] at h
    norm_num at h
    linarith only [h]
  have hm : 0 < m := pow_pos (by norm_num) p
  have hm1 : 1 ≤ m := hm
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hmp : 1 ≤ (2:ℝ)^p := one_le_pow₀ (by norm_num)
  have hg : 1 ≤ g := by
    have hg' : (1:ℝ) ≤ (2:ℝ)^p*(4*Real.log 8) := by
      exact one_le_mul_of_one_le_of_one_le hmp hlog
    have hre : (2:ℝ)^p*(4*Real.log 8) = 4*(2:ℝ)^p*Real.log 8 := by ring
    exact hg'.trans (hre.le.trans hGate)
  have hgpos : 0 < g := zero_lt_one.trans_le hg
  have hr : 0 < r := Real.exp_pos _
  have hU : 0 < U := by
    dsimp only [U]
    exact mul_pos (mul_pos (mul_pos ha hmR) hgpos) (pow_pos hr d)
  have hB : 0 < B := by
    dsimp only [B]
    exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hmR) hb) hgpos) (pow_pos hr d)
  have hX : Measurable X := original_law_occupation_measurable x hx _ t r
  have hY : Measurable Y := hX.pow_const _
  have hLo : ENNReal.ofReal (U^m) ≤ ∫⁻ ω, Y ω ∂P := by
    have h := (HLYGammaZeroNumeric.hly_literal_original_fbm_gamma_zero_raw_lower
      P x hx hH hd hDim hβ law t p hGate).2
    change ENNReal.ofReal ((a*(2:ℝ)^p*(1/H-β)*L*r^d)^m) ≤ _ at h
    have hmCast : (m:ℝ) = (2:ℝ)^p := by simp only [m, Nat.cast_pow, Nat.cast_ofNat]
    have he : a*(2:ℝ)^p*(1/H-β)*L*r^d=U := by
      rw [← hmCast]
      dsimp only [U,g]
      ring
    rwa [he] at h
  have hXc (ω : Ω) : X ω ≤ Xc ω :=
    Measure.restrict_mono_set μ Metric.ball_subset_closedBall _
  have hUpper : (∫⁻ ω, Y ω ^ 2 ∂P) ≤ ENNReal.ofReal (B^(2*m)) := by
    have hraw := hUp (β := β) (L := L) hg t (2*m)
    change (∫⁻ ω, Xc ω ^ (2*m) ∂P) ≤
      ((2*m).factorial : ℝ≥0∞)*(ENNReal.ofReal (b*g*r^d))^(2*m) at hraw
    have hfac : ((2*m).factorial : ℝ≥0∞) ≤ ENNReal.ofReal ((2*(m:ℝ))^(2*m)) := by
      rw [← ENNReal.ofReal_natCast]
      apply ENNReal.ofReal_le_ofReal
      exact_mod_cast Nat.factorial_le_pow (2*m)
    have hnon : 0 ≤ b*g*r^d := (mul_pos (mul_pos hb hgpos) (pow_pos hr d)).le
    have he : (fun ω => Y ω ^ 2) = (fun ω => X ω ^ (2*m)) := by
      funext ω
      dsimp only [Y]
      rw [← pow_mul, Nat.mul_comm m 2]
    rw [he]
    calc
      _ ≤ ∫⁻ ω, Xc ω ^ (2*m) ∂P :=
        lintegral_mono (fun ω => pow_le_pow_left' (hXc ω) _)
      _ ≤ _ := hraw
      _ ≤ ENNReal.ofReal ((2*(m:ℝ))^(2*m))*(ENNReal.ofReal (b*g*r^d))^(2*m) :=
        mul_le_mul_right' hfac _
      _ = _ := by
        rw [← ENNReal.ofReal_pow hnon, ← ENNReal.ofReal_mul (pow_nonneg (by positivity) _)]
        congr 1
        rw [← mul_pow]
        congr 1
        dsimp only [B]
        ring
  have hHalf : 0 ≤ Lhalf := by dsimp only [Lhalf]; positivity
  have hM : ENNReal.ofReal Lhalf + ENNReal.ofReal Lhalf ≤ ∫⁻ ω, Y ω ∂P := by
    rw [← ENNReal.ofReal_add hHalf hHalf]
    have he : Lhalf+Lhalf=U^m := by dsimp only [Lhalf]; ring
    rw [he]
    exact hLo
  have hProb := anchored_paley_zygmund P Y hY ENNReal.ofReal_ne_top
    (ENNReal.ofReal_pos.mpr (pow_pos hB (2*m))).ne' ENNReal.ofReal_ne_top hM hUpper
  have hsets : {ω | ENNReal.ofReal Lhalf ≤ Y ω} ⊆
      {ω | ENNReal.ofReal (U/2) ≤ X ω} := by
    intro ω hω
    change ENNReal.ofReal Lhalf ≤ X ω ^ m at hω
    change ENNReal.ofReal (U/2) ≤ X ω
    by_contra! hfalse
    have hPow := (ENNReal.pow_lt_pow_left_iff hm.ne').2 hfalse
    rw [← ENNReal.ofReal_pow (div_nonneg hU.le (by norm_num))] at hPow
    exact (not_lt_of_ge (hω.trans' (ENNReal.ofReal_le_ofReal (half_raw_moment_le hU.le hm1)))) hPow
  have hRatio : (ENNReal.ofReal Lhalf)^2 / ENNReal.ofReal (B^(2*m)) =
      ENNReal.ofReal ((a/(2*b))^(2*m)/4) := by
    rw [← ENNReal.ofReal_pow hHalf, ← ENNReal.ofReal_div_of_pos (pow_pos hB (2*m))]
    congr 1
    have hscale : U/B = a/(2*b) := by
      dsimp only [U,B]
      field_simp [hb.ne',hmR.ne',hgpos.ne',hr.ne',(pow_pos hr d).ne'] <;> ring
    dsimp only [Lhalf]
    rw [div_pow, ← pow_mul, Nat.mul_comm m 2]
    calc
      _ = ((U^(2*m))/(B^(2*m)))/4 := by ring
      _ = _ := by rw [← div_pow,hscale]
  change ENNReal.ofReal ((a/(2*b))^(2*m)/4) ≤ P {ω | ENNReal.ofReal (U/2) ≤ X ω}
  rw [← hRatio]
  exact hProb.trans (measure_mono hsets)

end
end HLYGammaZeroTail
end CriticalRange

#check CriticalRange.HLYGammaZeroTail.hly_original_fbm_raw_aperture_lower_tail
#print axioms CriticalRange.HLYGammaZeroTail.hly_original_fbm_raw_aperture_lower_tail
