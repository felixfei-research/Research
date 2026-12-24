import CriticalRange.HLYLiteralRootedFBMIngress
import CriticalRange.HLYLiteralRootedOccupationTonelli
import CriticalRange.HLYRootedGroupedNumericCoefficient
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Original-law gamma-zero raw lower moment. The parameter volume is
literal Euclidean volume. The integration sites lie in the open
parameter aperture; the measured event uses closed spatial balls about
the actual field value at the anchor. No edge independence is used. -/

open MeasureTheory Function
open scoped BigOperators ENNReal

namespace CriticalRange
namespace HLYGammaZeroNumeric
noncomputable section

private def hlyActualRawLowerWidth (r : ℝ) (p : ℕ) : ℕ → ℝ
  | 0 => r / (4 * (2 : ℝ) ^ p)
  | k + 1 => r * hlyGammaZeroRelative p k / 4

private theorem hly_actual_raw_width_budget (r : ℝ) (p : ℕ) :
    hlyFlatWidthBudget (hlyActualRawLowerWidth r p) p = r / 4 := by
  let B := r / (4 * (2 : ℝ) ^ p)
  have hn : 0 < (2 : ℝ) ^ p := by positivity
  have hstep (k : ℕ) : hlyActualRawLowerWidth r p (k + 1) = B * (2 : ℝ) ^ k := by
    simp only [hlyActualRawLowerWidth, hlyGammaZeroRelative, B]
    field_simp [hn.ne'] <;> ring
  have hNat : (∑ k ∈ Finset.range p, (2 : ℕ) ^ k) + 1 = 2 ^ p := by
    simpa only [Nat.add_comm] using hly_rooted_doubling_tail_count p
  have hcount : (∑ k ∈ Finset.range p, (2 : ℝ) ^ k) + 1 = 2 ^ p := by
    exact_mod_cast hNat
  unfold hlyFlatWidthBudget
  rw [Finset.sum_range_succ']
  have hsum : (∑ k ∈ Finset.range p, hlyActualRawLowerWidth r p (k + 1)) =
      B * (∑ k ∈ Finset.range p, (2 : ℝ) ^ k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => hstep k)
  rw [hsum]
  change B * (∑ k ∈ Finset.range p, (2 : ℝ) ^ k) + B = r / 4
  calc
    _ = B * ((∑ k ∈ Finset.range p, (2 : ℝ) ^ k) + 1) := by ring
    _ = B * (2 : ℝ) ^ p := by rw [hcount]
    _ = _ := by dsimp only [B]; field_simp [hn.ne'] <;> ring

private theorem hly_actual_raw_terminal_width_eq (d p : ℕ) (r : ℝ) :
    hlyTerminalRootBirthProduct (fun u => (u / (4 * Real.pi * Real.sqrt (d : ℝ))) ^ d)
        (hlyActualRawLowerWidth r p) p =
      hlyGroupedRootWidth d p (r / (16 * Real.pi * Real.sqrt (d : ℝ))) := by
  have h0 :
      hlyActualRawLowerWidth r p 0 / (4 * Real.pi * Real.sqrt (d : ℝ)) =
        (r / (16 * Real.pi * Real.sqrt (d : ℝ))) / (2 : ℝ) ^ p := by
    simp only [hlyActualRawLowerWidth, div_div]
    congr 1 <;> ring
  have hS (k : ℕ) :
      hlyActualRawLowerWidth r p (k + 1) / (4 * Real.pi * Real.sqrt (d : ℝ)) =
        (r / (16 * Real.pi * Real.sqrt (d : ℝ))) * hlyGammaZeroRelative p k := by
    simp only [hlyActualRawLowerWidth, div_div, div_mul_eq_mul_div]
    congr 1 <;> ring
  simp only [hlyTerminalRootBirthProduct, hlyGroupedRootWidth, h0, hS]

private theorem hly_actual_raw_floor {H β L : ℝ} (hH : 0 < H) (hL : 0 ≤ L)
    (hΔ : 0 ≤ 1 / H - β) (p : ℕ) :
    Real.exp (-L) ≤ hlyFlatShellFloor (hlyGammaZeroScale L β ((1 / H - β) / 2) p) p ^ H := by
  let c := (1 / H - β) / 2
  have hc : 0 ≤ c := div_nonneg hΔ (by norm_num)
  cases p with
  | zero =>
    change Real.exp (-L) ≤ hlyGammaZeroScale L β c 0 1 ^ H
    have hq : β + c * hlyGammaZeroRelative 0 1 = 1 / H := by
      norm_num [hlyGammaZeroRelative, c] <;> ring
    rw [hlyGammaZeroScale, hq, ← Real.exp_mul, Real.exp_le_exp]
    exact le_of_eq (by field_simp [hH.ne'] <;> ring)
  | succ p =>
    have hHi : H * (β + c) ≤ 1 := calc
      _ ≤ H * (1 / H) :=
        mul_le_mul_of_nonneg_left (by dsimp only [c]; linarith) hH.le
      _ = 1 := by field_simp [hH.ne']
    rw [hlyFlatShellFloor, max_eq_right (Nat.succ_le_succ (Nat.zero_le p))]
    exact hly_gamma_zero_scale_inc_floor hL hc hH.le hHi le_rfl

/-- One matched raw bound for the literal original isotropic fBM law.
For fixed beta the finite gate is exactly 4·2^p·log 8 ≤ ΔL. The
positive constant does not depend on beta, L, p, or the anchor. -/
theorem hly_literal_original_fbm_gamma_zero_raw_lower
    {Ω : Type} [MeasurableSpace Ω] {N d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable x) {H β L : ℝ} (hH : 0 < H) (hd : 0 < d)
    (hDim : H * (d : ℝ) = (N : ℝ)) (hβ : β < 1 / H)
    (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (t : EuclideanSpace ℝ (Fin N)) (p : ℕ)
    (hGate : 4 * (2 : ℝ) ^ p * Real.log 8 ≤ (1 / H - β) * L) :
    let r := Real.exp (-L)
    let a :=
      (hlyAddressHaarConstant (volume : Measure (EuclideanSpace ℝ (Fin N))) / 256) *
        (Real.exp (-(1 : ℝ) / 6) / (64 * Real.pi * Real.sqrt (d : ℝ))) ^ d
    0 < a ∧
      ENNReal.ofReal ((a * ((2 : ℕ) ^ p : ℝ) * (1 / H - β) * L * r ^ d) ^ ((2 : ℕ) ^ p)) ≤
        ∫⁻ ω, (hlyLiteralAnchoredOccupation (volume.restrict (Metric.ball t (r ^ β)))
          (fun ω z => x (ω, z)) t r ω) ^ ((2 : ℕ) ^ p) ∂P := by
  classical
  let m : ℕ := (2 : ℕ) ^ p
  let Δ := 1 / H - β
  let c := Δ / 2
  let r := Real.exp (-L)
  let R := r ^ β
  let s := hlyGammaZeroScale L β c p
  let w := hlyActualRawLowerWidth r p
  let X : Ω → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d) :=
    fun ω z => x (ω, z)
  let μ : Measure (EuclideanSpace ℝ (Fin N)) := volume
  let κ := hlyAddressHaarConstant μ
  let D := κ * Δ * L / 4
  let A := r / (16 * Real.pi * Real.sqrt (d : ℝ))
  let C := hlyAddressRadialCost μ s
  let E := Real.exp (-(1 : ℝ) / 6)
  let Q := (64 : ℝ) * Real.pi * Real.sqrt (d : ℝ)
  let a := (κ / 256) * (E / Q) ^ d
  let eM := Real.exp (-((m * d : ℕ) : ℝ) / 6)
  have hmR : (m : ℝ) = (2 : ℝ) ^ p := by simp only [m, Nat.cast_pow, Nat.cast_ofNat]
  suffices hLocal : 0 < a ∧
      ENNReal.ofReal ((a * (m : ℝ) * Δ * L * r ^ d) ^ m) ≤
        ∫⁻ ω, (hlyLiteralAnchoredOccupation (μ.restrict (Metric.ball t R)) X t r ω) ^ m ∂P by
    simpa only [hmR, Nat.cast_ofNat] using hLocal

  have hΔ : 0 < Δ := sub_pos.2 hβ
  have hlog : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hGatePos : 0 < 4 * (2 : ℝ) ^ p * Real.log 8 := by positivity
  have hL : 0 < L := by
    by_contra! hL
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hΔ.le hL))
      (hGatePos.trans_le hGate)
  have hc : 0 < c := div_pos hΔ (by norm_num)
  have hn : 0 < (2 : ℝ) ^ p := by positivity
  have hsmall : 2 * Real.log 8 ≤ c * L / (2 : ℝ) ^ p := by
    apply (le_div_iff₀ hn).2
    calc
      _ = (4 * (2 : ℝ) ^ p * Real.log 8) / 2 := by ring
      _ ≤ (Δ * L) / 2 := div_le_div_of_nonneg_right hGate (by norm_num)
      _ = _ := by dsimp only [c]; ring
  have hS (k : ℕ) : 0 < s k := hly_gamma_zero_scale_pos L β c p k
  have hStep (k : ℕ) : s (k + 1) ≤ s k / 8 :=
    (hly_gamma_zero_shell_ladder hL.le hc.le p k hsmall).1
  have hr : 0 < r := Real.exp_pos _
  have hW (k : ℕ) : 0 < w k := by
    cases k with
    | zero => simp only [w, hlyActualRawLowerWidth]; positivity
    | succ k => simp only [w, hlyActualRawLowerWidth, hlyGammaZeroRelative]; positivity
  have hBudget : hlyFlatWidthBudget w p ≤ r :=
    (hly_actual_raw_width_budget r p).le.trans (by linarith)
  have hFloor : r ≤ hlyFlatShellFloor s p ^ H :=
    hly_actual_raw_floor hH hL.le hΔ.le p
  have hR : Real.exp (-β * L) = R := by
    dsimp only [R, r]
    rw [← Real.exp_mul]
    congr 1 <;> ring
  have hCut : (15 / 28 : ℝ) * s 0 < R := by
    have hs0 : s 0 ≤ R := by
      rw [← hR]
      exact hly_gamma_zero_scale_le_outer hL.le hc.le p 0
    have ht : (15 / 28 : ℝ) * s 0 < s 0 := by
      simpa only [one_mul] using
        mul_lt_mul_of_pos_right (by norm_num : (15 / 28 : ℝ) < 1) (hS 0)
    exact ht.trans_le hs0

  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hNR : 0 < (N : ℝ) := by
    rw [← hDim]
    exact mul_pos hH hdR
  have hN : 0 < N := by exact_mod_cast hNR
  letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  letI : Nontrivial (EuclideanSpace ℝ (Fin N)) := inferInstance
  have hBall : 0 < μ.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    ENNReal.toReal_pos
      (Metric.measure_ball_pos μ (0 : EuclideanSpace ℝ (Fin N)) (by norm_num : (0 : ℝ) < 1)).ne'
      measure_ball_ne_top
  have hκ : 0 < κ := by
    unfold κ hlyAddressHaarConstant
    rw [finrank_euclideanSpace_fin]
    exact mul_pos hNR hBall
  have hE : 0 < E := Real.exp_pos _
  have hQ : 0 < Q := mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.sqrt_pos.2 hdR)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hX : Measurable (Function.uncurry X) := hx
  have hMoment := hly_literal_anchored_lower_moment_of_joint_input (r := r) (R := R)
    P μ X hX hH hd hDim s w p t hS hStep hW hBudget hFloor hCut (fun z _ =>
      hly_rooted_fbm_finite_input_of_literal_law P x hx law (fun j => j.elim t z))

  have hC (k : ℕ) : D * hlyGammaZeroRelative p k ≤ C k := calc
    _ = κ * ((c / 2) * hlyGammaZeroRelative p k * L) := by dsimp only [D, c]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hly_gamma_zero_shell_ladder hL.le hc.le p k hsmall).2 hκ.le
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hGrouped := hly_matched_grouped_lower_coefficient d p hA hD C hC
  have hWidth : hlyTerminalHitCoeff d p w = eM * hlyGroupedRootWidth d p A :=
    congrArg (fun y : ℝ => eM * y) (hly_actual_raw_terminal_width_eq d p r)
  have hA4 : A / 4 = r / Q := by
    simp only [A, Q, div_div]
    congr 1 <;> ring
  have hEQR : (E / Q) * r = E * (r / Q) := by ring
  have hScale : a * (m : ℝ) * Δ * L * r ^ d =
      E ^ d * ((A / 4) ^ d * (D * (2 : ℝ) ^ p / 64)) := calc
    _ = ((E / Q) * r) ^ d * (D * (2 : ℝ) ^ p / 64) := by
      rw [hmR, mul_pow (E / Q) r d]
      dsimp only [a, D]
      ring
    _ = _ := by rw [hEQR, mul_pow E (r / Q) d, hA4]; ring
  have hExp : (E ^ d) ^ m = eM := by
    rw [← pow_mul]
    dsimp only [E, eM]
    rw [← Real.exp_nat_mul]
    congr 1 <;> simp only [Nat.cast_mul] <;> ring
  have hMatch : (a * (m : ℝ) * Δ * L * r ^ d) ^ m ≤
      hlyTerminalHitCoeff d p w * hlyGroupedRootRadial p C := calc
    _ = eM * (((A / 4) ^ d * (D * (2 : ℝ) ^ p / 64)) ^ m) := by
      rw [hScale, mul_pow, hExp]
    _ ≤ eM * (hlyGroupedRootWidth d p A * hlyGroupedRootRadial p C) :=
      mul_le_mul_of_nonneg_left hGrouped (Real.exp_pos _).le
    _ = _ := by rw [hWidth]; ring
  exact ⟨ha, (ENNReal.ofReal_le_ofReal hMatch).trans hMoment⟩

end
end HLYGammaZeroNumeric
end CriticalRange
