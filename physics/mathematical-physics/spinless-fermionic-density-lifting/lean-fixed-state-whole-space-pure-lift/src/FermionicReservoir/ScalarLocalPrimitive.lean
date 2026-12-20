import FermionicReservoir.ScalarWeakPrimitive
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Locally integrable scalar primitive pairs with compact weak tests

The derivative need not be globally L¹. Cut it off on a finite interval
containing the entire test support and 0, then use the genuine global
primitive identity. The change in additive constant pairs to zero.
-/

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace FermionicReservoir

noncomputable def weakLocalPrimitive (j : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, j s

theorem weakLocalPrimitive_continuous {j : ℝ → ℝ} (hj : LocallyIntegrable j volume) :
    Continuous (weakLocalPrimitive j) := by
  apply intervalIntegral.continuous_primitive
  intro a b
  rw [intervalIntegrable_iff]
  exact (hj.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc

theorem compactSmooth_integral_deriv_zero {φ : ℝ → ℝ}
    (hC : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ) :
    (∫ t, deriv φ t) = 0 := by
  obtain ⟨R, hR⟩ : BddBelow (tsupport φ) := hK.isCompact.bddBelow
  let L := R - 1
  have hLR : L < R := by dsimp [L]; linarith
  have hz : φ L = 0 := by
    apply Function.notMem_support.mp
    intro h
    exact not_le_of_gt hLR (hR (subset_tsupport _ h))
  calc
    _ = ∫ t in Ici L, deriv φ t := by
      rw [← integral_indicator measurableSet_Ici]
      apply integral_congr_ae
      filter_upwards with t
      by_cases ht : t ∈ Ici L
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht]
        apply Function.notMem_support.mp
        intro hh
        have hlt : t < L := lt_of_not_ge ht
        exact (not_le_of_gt (hlt.trans hLR)) (hR (support_deriv_subset hh))
    _ = -φ L := compactSmooth_integral_deriv_Ici φ hC hK L
    _ = 0 := by rw [hz, neg_zero]

theorem weakLocalPrimitive_weak_pairing (j : ℝ → ℝ) (hj : LocallyIntegrable j volume)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ) :
    (∫ t, weakLocalPrimitive j t * deriv φ t) = -(∫ t, j t * φ t) := by
  obtain ⟨R, hR, hB⟩ := hK.isCompact.isBounded.exists_pos_norm_le
  let J := Icc (-R) R
  have hSupp : tsupport φ ⊆ J := by
    intro t ht
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hB t ht)
  have hJ : MeasurableSet J := measurableSet_Icc
  have h0 : (0 : ℝ) ∈ J := ⟨by linarith, hR.le⟩
  let j₀ := J.indicator j
  have hj₀ : Integrable j₀ volume := (integrable_indicator_iff hJ).2
    (hj.integrableOn_isCompact isCompact_Icc)
  have hDe : Integrable (deriv φ) volume :=
    (hφ.continuous_deriv (by simp)).integrable_of_hasCompactSupport hK.deriv
  have hloc (t : ℝ) (ht : t ∈ J) : weakLocalPrimitive j t = weakLocalPrimitive j₀ t := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hsJ : s ∈ J := uIcc_subset_Icc h0 ht hs
    exact (indicator_of_mem hsJ _).symm
  have hbridge (t : ℝ) :
      weakLocalPrimitive j₀ t = weakPrimitive j₀ t - weakPrimitive j₀ 0 :=
    (intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := t) (f := j₀)
      (μ := volume) hj₀.integrableOn hj₀.integrableOn).symm
  have heLeft (t : ℝ) : weakLocalPrimitive j t * deriv φ t =
      (weakPrimitive j₀ t - weakPrimitive j₀ 0) * deriv φ t := by
    by_cases ht : t ∈ J
    · rw [hloc t ht, hbridge]
    · have hzero : deriv φ t = 0 := Function.notMem_support.mp (fun hz => ht (hSupp (support_deriv_subset hz)))
      rw [hzero, mul_zero, mul_zero]
  have heRight (t : ℝ) : j₀ t * φ t = j t * φ t := by
    by_cases ht : t ∈ J
    · change J.indicator j t * φ t = _
      rw [indicator_of_mem ht]
    · have hzero : φ t = 0 :=
        Function.notMem_support.mp (fun hz => ht (hSupp (subset_tsupport _ hz)))
      rw [hzero, mul_zero, mul_zero]
  have hpInt : Integrable (fun t => weakPrimitive j₀ t * deriv φ t) volume := by
    simpa only [smul_eq_mul] using
      (weakPrimitive_continuous hj₀).locallyIntegrable.integrable_smul_right_of_hasCompactSupport
        (hφ.continuous_deriv (by simp)) hK.deriv
  simp_rw [heLeft, sub_mul]
  rw [integral_sub hpInt (hDe.const_mul _), integral_const_mul,
      compactSmooth_integral_deriv_zero hφ hK, mul_zero, sub_zero,
      weakPrimitive_weak_pairing j₀ hj₀ φ hφ hK]
  simp_rw [heRight]

end FermionicReservoir
