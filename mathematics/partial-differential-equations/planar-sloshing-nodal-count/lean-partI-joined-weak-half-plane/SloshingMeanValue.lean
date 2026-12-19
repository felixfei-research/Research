import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

open MeasureTheory Set Metric
namespace SloshingNeumann

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem plane_weak_reflected_gradient_zero (F : Plane → ℝ)
    (hF : Integrable (fun z => F z ^ (2:ℕ)))
    (hLocal : ∀ x : Plane, ∀ R > 0, IntegrableOn F (ball x R))
    (hMean : ∀ x : Plane, ∀ R > 0,
      (∫ z in ball x R, F z) = (Real.pi * R^2) * F x) :
    ∀ x, F x = 0 := by
  intro x
  by_contra hx
  let M := ∫ z, F z ^ (2:ℕ)
  let c := Real.pi * F x^2
  have hc : 0 < c := mul_pos Real.pi_pos (sq_pos_of_ne_zero hx)
  let R := |M/c| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let B := ball x R
  have hB : volume B = ENNReal.ofReal (Real.pi * R^2) := by
    rw [show B = ball x R from rfl, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_mul Real.pi_pos.le, mul_comm]
    congr 1
    rw [pow_two, pow_two, ENNReal.ofReal_mul hR.le]
  letI : IsFiniteMeasure (volume.restrict B) :=
    ⟨by simp [Measure.restrict_apply MeasurableSet.univ, hB]⟩
  have h₁ : Integrable F (volume.restrict B) := hLocal x R hR
  have h₂ : Integrable (fun z => F z^2) (volume.restrict B) := hF.integrableOn
  have hm := hMean x R hR
  change (∫ z in B, F z) = _ at hm
  have hs : 0 ≤ ∫ z in B, (F z - F x)^2 := by
    apply integral_nonneg
    intro z
    exact sq_nonneg _
  have he : (fun z => (F z - F x)^2) =
      (fun z => (F z^2 - 2*F x*F z) + F x^2) := by
    funext z
    ring
  rw [he] at hs
  let Z := fun z => F z^2 - (2*F x)*F z
  have hZ : Integrable Z (volume.restrict B) := h₂.sub (h₁.const_mul _)
  change 0 ≤ ∫ z in B, Z z + (fun _ : Plane => F x^2) z at hs
  rw [integral_add hZ (integrable_const _)] at hs
  have hZe : (∫ z in B, Z z) = (∫ z in B, F z^2) - (2*F x)*(∫ z in B, F z) := by
    unfold Z
    exact (integral_sub h₂ (h₁.const_mul (2*F x))).trans (by rw [integral_const_mul])
  rw [hZe, hm, integral_const] at hs
  have hVol : (volume.restrict B).real univ = Real.pi * R^2 := by
    simp [measureReal_def, Measure.restrict_apply MeasurableSet.univ, hB,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi*R^2)]
  rw [hVol, smul_eq_mul] at hs
  have hbound : R^2*c ≤ M := by
    have hle := setIntegral_le_integral (s := B) hF
      (Filter.Eventually.of_forall fun z => sq_nonneg (F z))
    dsimp [M,c]
    nlinarith [hs, hle]
  have hMnon : 0 ≤ M := integral_nonneg fun z => sq_nonneg _
  have hRatio : M/c < R := by dsimp [R]; linarith [le_abs_self (M/c)]
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg (M/c)]
  exact (not_lt_of_ge hbound)
    ((div_lt_iff₀ hc).1 (hRatio.trans_le (by nlinarith)))

theorem finite_energy_reflected_correction_constant
    (U V : Plane → ℝ)
    (D : Plane → Plane →L[ℝ] ℝ)
    (hd : ∀ z, HasFDerivAt (fun p => U p - V p) (D z) z)
    (hEnergy : ∀ v : Plane, Integrable (fun z => (D z v)^2))
    (hLocal : ∀ v x : Plane, ∀ R > 0, IntegrableOn (fun z => D z v) (ball x R))
    (hMean : ∀ v x : Plane, ∀ R > 0,
      (∫ z in ball x R, D z v) = (Real.pi * R^2) * D x v) :
    ∃ k : ℝ, ∀ z, U z - V z = k := by
  have hz (z : Plane) : D z = 0 := by
    ext v
    exact plane_weak_reflected_gradient_zero (fun p => D p v) (hEnergy v) (hLocal v) (hMean v) z
  have hconst : ∀ x y : Plane, U x - V x = U y - V y := by
    apply is_const_of_fderiv_eq_zero (𝕜 := ℝ)
    · exact fun x => (hd x).differentiableAt
    · intro x
      rw [(hd x).fderiv, hz]
  exact ⟨U 0 - V 0, fun z => hconst z 0⟩

end SloshingNeumann
