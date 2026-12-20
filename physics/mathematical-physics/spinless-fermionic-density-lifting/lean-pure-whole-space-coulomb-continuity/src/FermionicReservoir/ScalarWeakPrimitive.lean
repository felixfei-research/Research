import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Scalar cumulative as a true weak primitive

An actual real L¹ derivative is integrated on the negative half-line.
This proves the defining distributional identity for the resulting
continuous function by a finite FTC and Fubini calculation, without
the generic distribution theory or a supplied primitive premise.
-/

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace FermionicReservoir

noncomputable def weakPrimitive (j : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Iic t, j s

theorem weakPrimitive_continuous {j : ℝ → ℝ} (hj : Integrable j volume) :
    Continuous (weakPrimitive j) := by
  have he : weakPrimitive j = fun t => (∫ s in (0 : ℝ)..t, j s) + weakPrimitive j 0 := by
    funext t
    exact sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := t)
      (f := j) (μ := volume) hj.integrableOn hj.integrableOn)
  rw [he]
  exact (intervalIntegral.continuous_primitive (fun _ _ => hj.intervalIntegrable) 0).add continuous_const

theorem compactSmooth_integral_deriv_Ici (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ) (s : ℝ) :
    (∫ t in Ici s, deriv φ t) = -φ s := by
  obtain ⟨R, hR⟩ : BddAbove (tsupport φ) := hK.isCompact.bddAbove
  let T := max R s + 1
  have hTR : R < T := by dsimp [T]; linarith [le_max_left R s]
  have hTs : s < T := by dsimp [T]; linarith [le_max_right R s]
  have hEnd : φ T = 0 := by
    apply Function.notMem_support.mp
    intro hh
    exact not_le_of_gt hTR (hR (subset_tsupport _ hh))
  have hDiff := hφ.differentiable (by simp)
  have hCont := hφ.continuous_deriv (by simp)
  have hφI : Integrable (deriv φ) volume := hCont.integrable_of_hasCompactSupport hK.deriv
  have hEq : (∫ t in Ici s, deriv φ t) = ∫ t in Ioc s T, deriv φ t := by
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    have hn : ∀ᵐ t : ℝ ∂volume, t ≠ s := by simp [ae_iff]
    filter_upwards [hn] with t ht
    by_cases hst : s < t
    · by_cases htt : t ≤ T
      · rw [indicator_of_mem (mem_Ici.mpr hst.le),
            indicator_of_mem (mem_Ioc.mpr ⟨hst, htt⟩)]
      · have hD : deriv φ t = 0 := by
          apply Function.notMem_support.mp
          intro hh
          exact not_le_of_gt (hTR.trans (lt_of_not_ge htt)) (hR (support_deriv_subset hh))
        rw [indicator_of_mem (mem_Ici.mpr hst.le), hD]
        exact (indicator_of_notMem (fun h => htt h.2) _).symm
    · have hts : t < s := lt_of_le_of_ne (le_of_not_gt hst) ht
      have hci : t ∉ Ici s := fun h => (not_le_of_gt hts) (mem_Ici.mp h)
      have hoc : t ∉ Ioc s T := fun h => hst (mem_Ioc.mp h).1
      rw [indicator_of_notMem hci, indicator_of_notMem hoc]
  rw [hEq, ← intervalIntegral.integral_of_le hTs.le, intervalIntegral.integral_deriv_eq_sub]
  · rw [hEnd, zero_sub]
  · exact fun t _ => hDiff t
  · exact hφI.intervalIntegrable

theorem weakPrimitive_weak_pairing (j : ℝ → ℝ) (hj : Integrable j volume)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ) :
    (∫ t, weakPrimitive j t * deriv φ t) = -(∫ s, j s * φ s) := by
  let H : ℝ × ℝ → ℝ := { z : ℝ × ℝ | z.1 ≤ z.2 }.indicator
    (fun z => j z.1 * deriv φ z.2)
  have hφI : Integrable (deriv φ) volume :=
    (hφ.continuous_deriv (by simp)).integrable_of_hasCompactSupport hK.deriv
  have hHI : Integrable H ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (hj.mul_prod hφI).indicator (measurableSet_le measurable_fst measurable_snd)
  have hinS (t : ℝ) : (∫ s : ℝ, H (s,t)) = weakPrimitive j t * deriv φ t := by
    unfold weakPrimitive
    rw [← integral_mul_const, ← integral_indicator measurableSet_Iic]
    apply integral_congr_ae
    filter_upwards with s
    by_cases h : s ≤ t <;> simp [H, h]
  have hinT (s : ℝ) : (∫ t : ℝ, H (s,t)) = -(j s * φ s) := by
    have he : (∫ t : ℝ, H (s,t)) = j s * (∫ t in Ici s, deriv φ t) := by
      rw [← integral_const_mul, ← integral_indicator measurableSet_Ici]
      apply integral_congr_ae
      filter_upwards with t
      by_cases h : s ≤ t <;> simp [H, h]
    rw [he, compactSmooth_integral_deriv_Ici φ hφ hK, mul_neg]
  calc
    _ = ∫ t, ∫ s, H (s,t) := integral_congr_ae (Eventually.of_forall fun t => (hinS t).symm)
    _ = ∫ s, ∫ t, H (s,t) := by
      exact (integral_integral_swap (f := fun s t => H (s,t))
        (show Integrable (Function.uncurry (fun s t => H (s,t)))
          ((volume : Measure ℝ).prod (volume : Measure ℝ)) from hHI)).symm
    _ = ∫ s, -(j s * φ s) := integral_congr_ae (Eventually.of_forall hinT)
    _ = _ := integral_neg _

end FermionicReservoir
