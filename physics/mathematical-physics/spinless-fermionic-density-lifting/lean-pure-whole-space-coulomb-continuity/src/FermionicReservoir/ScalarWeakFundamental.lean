import FermionicReservoir.ScalarWeakPrimitive
import FermionicReservoir.ScalarTestUniqueness

/-!
# Scalar weak derivative reconstructed as an actual primitive plus constant

The zero-derivative argument uses actual primitives of arbitrary smooth
test functions of zero integral, with a constructed nonzero test for
fixing the constant. It does not assume that eliminating distributional
derivatives eliminates all measurable oscillations.
-/

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace FermionicReservoir

private theorem weakPrimitive_hasDerivAt_of_continuous {j : ℝ → ℝ}
    (hC : Continuous j) (hI : Integrable j volume) (t : ℝ) :
    HasDerivAt (weakPrimitive j) (j t) t := by
  have he : weakPrimitive j = fun x => (∫ s in (0 : ℝ)..x, j s) + weakPrimitive j 0 := by
    funext x
    exact sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic
      (a := 0) (b := x) (f := j) (μ := volume) hI.integrableOn hI.integrableOn)
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (a := 0) (b := t) hI.intervalIntegrable
    hC.aestronglyMeasurable.stronglyMeasurableAtFilter hC.continuousAt).add_const _

theorem weakPrimitive_contDiff_of_contDiff {j : ℝ → ℝ}
    (hC : ContDiff ℝ ∞ j) (hI : Integrable j volume) :
    ContDiff ℝ ∞ (weakPrimitive j) := by
  rw [contDiff_infty_iff_deriv]
  have ht := weakPrimitive_hasDerivAt_of_continuous hC.continuous hI
  have he : deriv (weakPrimitive j) = j := funext (fun t => (ht t).deriv)
  rw [he]
  exact ⟨fun t => (ht t).differentiableAt, hC⟩

private theorem weakPrimitive_hasCompactSupport_of_zero_integral {j : ℝ → ℝ}
    (hK : HasCompactSupport j) (hJ : (∫ t, j t) = 0) :
    HasCompactSupport (weakPrimitive j) := by
  obtain ⟨R, hR, hbound⟩ := hK.isCompact.isBounded.exists_pos_norm_le
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc : IsCompact (Icc (-R) R))
  intro x hx
  by_contra hn
  have outside (y : ℝ) (hy : y ∉ Icc (-R) R) : j y = 0 := by
    apply Function.notMem_support.mp
    intro hs
    apply hy
    have hB := hbound y (subset_tsupport _ hs)
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hB)
  apply hx
  by_cases hxl : x < -R
  · unfold weakPrimitive
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    exact outside t (fun hy => (not_le_of_gt ((show t ≤ x from ht).trans_lt hxl)) hy.1)
  · have hxr : R < x := lt_of_not_ge (fun hx' => hn ⟨le_of_not_gt hxl, hx'⟩)
    unfold weakPrimitive
    rw [← integral_indicator measurableSet_Iic]
    have ht : (Iic x).indicator j = j := by
      funext t
      by_cases htx : t ∈ Iic x
      · exact indicator_of_mem htx _
      · rw [indicator_of_notMem htx]
        exact (outside t (fun h => htx (h.2.trans hxr.le))).symm
    rw [ht, hJ]

noncomputable def scalarReferenceTest : ℝ → ℝ :=
  smoothIntervalTest 0 2 1

theorem scalarReferenceTest_contDiff : ContDiff ℝ ∞ scalarReferenceTest :=
  smoothIntervalTest_contDiff _ _ _

theorem scalarReferenceTest_hasCompactSupport : HasCompactSupport scalarReferenceTest :=
  smoothIntervalTest_hasCompactSupport _ _ _

theorem scalarReferenceTest_mass_pos : 0 < ∫ t, scalarReferenceTest t := by
  have hx : scalarReferenceTest (1 : ℝ) = 1 := by
    unfold scalarReferenceTest smoothIntervalTest
    rw [Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num), mul_one]
  exact scalarReferenceTest_contDiff.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    scalarReferenceTest_hasCompactSupport (fun t => smoothIntervalTest_nonneg 0 2 1 t)
    (by rw [hx]; norm_num)

/-- Center any compact smooth test, then take its actual compact smooth primitive. -/
theorem exists_centeredReferencePrimitive (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφK : HasCompactSupport φ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ t, deriv ψ t = φ t - ((∫ x, φ x)/(∫ x, scalarReferenceTest x))*scalarReferenceTest t) := by
  let M := ∫ x, φ x
  let m := ∫ x, scalarReferenceTest x
  let j (t : ℝ) := φ t - (M/m)*scalarReferenceTest t
  have hRefI : Integrable scalarReferenceTest volume :=
    scalarReferenceTest_contDiff.continuous.integrable_of_hasCompactSupport
      scalarReferenceTest_hasCompactSupport
  have hφI : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hφK
  have hJc : ContDiff ℝ ∞ j := hφ.sub (contDiff_const.mul scalarReferenceTest_contDiff)
  have hJK : HasCompactSupport j := hφK.sub scalarReferenceTest_hasCompactSupport.mul_left
  have hJI := hJc.continuous.integrable_of_hasCompactSupport (μ := (volume : Measure ℝ)) hJK
  have hJm : (∫ t, j t) = 0 := by
    unfold j
    rw [integral_sub hφI (hRefI.const_mul _), integral_const_mul]
    change M - (M/m)*m = 0
    rw [div_mul_cancel₀ _ scalarReferenceTest_mass_pos.ne', sub_self]
  exact ⟨weakPrimitive j, weakPrimitive_contDiff_of_contDiff hJc hJI,
    weakPrimitive_hasCompactSupport_of_zero_integral hJK hJm,
    fun t => (weakPrimitive_hasDerivAt_of_continuous hJc.continuous hJI t).deriv⟩

theorem locallyIntegrable_constant_of_zero_weak_derivative (F : ℝ → ℝ)
    (hFm : Measurable F) (hF : LocallyIntegrable F volume)
    (hZero : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, deriv ψ x * F x) = 0) :
    ∃ C : ℝ, F =ᵐ[volume] fun _ => C := by
  let m : ℝ := ∫ t, scalarReferenceTest t
  let A : ℝ := ∫ t, scalarReferenceTest t * F t
  let C := A/m
  have hm : m ≠ 0 := scalarReferenceTest_mass_pos.ne'
  have hRefI : Integrable scalarReferenceTest volume :=
    scalarReferenceTest_contDiff.continuous.integrable_of_hasCompactSupport
      scalarReferenceTest_hasCompactSupport
  have hRefF : Integrable (fun t => scalarReferenceTest t * F t) volume := by
    simpa only [smul_eq_mul] using hF.integrable_smul_left_of_hasCompactSupport
      scalarReferenceTest_contDiff.continuous scalarReferenceTest_hasCompactSupport
  have hTest (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφK : HasCompactSupport φ) :
      (∫ t, φ t * (F t - C)) = 0 := by
    let M : ℝ := ∫ t, φ t
    let j (t : ℝ) := φ t - (M/m) * scalarReferenceTest t
    have hJc : ContDiff ℝ ∞ j :=
      hφ.sub (contDiff_const.mul scalarReferenceTest_contDiff)
    have hJK : HasCompactSupport j := hφK.sub scalarReferenceTest_hasCompactSupport.mul_left
    have hJI : Integrable j volume := hJc.continuous.integrable_of_hasCompactSupport hJK
    have hφI : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hφK
    have hJm : (∫ t, j t) = 0 := by
      unfold j
      rw [integral_sub hφI (hRefI.const_mul _), integral_const_mul]
      change M - (M/m)*m = 0
      rw [div_mul_cancel₀ _ hm, sub_self]
    have hg := hZero (weakPrimitive j) (weakPrimitive_contDiff_of_contDiff hJc hJI)
      (weakPrimitive_hasCompactSupport_of_zero_integral hJK hJm)
    have hJDer : deriv (weakPrimitive j) = j := funext (fun t =>
      (weakPrimitive_hasDerivAt_of_continuous hJc.continuous hJI t).deriv)
    rw [hJDer] at hg
    have hφF : Integrable (fun t => φ t * F t) volume := by
      simpa only [smul_eq_mul] using hF.integrable_smul_left_of_hasCompactSupport
        hφ.continuous hφK
    have hhg (t : ℝ) : j t * F t = φ t * F t - (M/m)*(scalarReferenceTest t * F t) := by
      unfold j
      ring
    simp_rw [hhg] at hg
    rw [integral_sub hφF (hRefF.const_mul _), integral_const_mul] at hg
    have heq (t : ℝ) : φ t * (F t-C) = φ t * F t - C * φ t := by ring
    simp_rw [heq]
    rw [integral_sub hφF (hφI.const_mul _), integral_const_mul]
    change (∫ t, φ t * F t) - (A/m) * M = 0
    change (∫ t, φ t * F t) - (M/m)*A = 0 at hg
    convert hg using 2 <;> ring
  have out := ae_zero_of_locallyIntegrable_scalar_smooth_tests (fun t => F t-C)
    (hFm.sub measurable_const) (hF.sub (locallyIntegrable_const C)) hTest
  refine ⟨C, ?_⟩
  filter_upwards [out] with t ht
  exact sub_eq_zero.mp ht

/-- Usual weak derivative tested against all compactly supported smooth functions. -/
def ScalarWeakDerivative (u j : ℝ → ℝ) : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ x, deriv ψ x * u x) = -(∫ x, ψ x * j x)

theorem scalarWeakDerivative_continuous_representative (u j : ℝ → ℝ)
    (huM : Measurable u) (hu : LocallyIntegrable u volume)
    (hj : Integrable j volume) (hd : ScalarWeakDerivative u j) :
    ∃ C : ℝ, u =ᵐ[volume] fun t => weakPrimitive j t + C := by
  have hc := weakPrimitive_continuous hj
  let F (t : ℝ) := u t - weakPrimitive j t
  have hF : LocallyIntegrable F volume := hu.sub hc.locallyIntegrable
  have hFm : Measurable F := huM.sub hc.measurable
  have hZero (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφK : HasCompactSupport φ) :
      (∫ t, deriv φ t * F t) = 0 := by
    have hg0 := weakPrimitive_weak_pairing j hj φ hφ hφK
    have hPair : (∫ t, deriv φ t * weakPrimitive j t) = -(∫ t, φ t * j t) := by
      simpa only [mul_comm] using hg0
    have hDerivC := hφ.continuous_deriv (by simp)
    have hDerivK := hφK.deriv
    have hI₁ : Integrable (fun t => deriv φ t * u t) volume := by
      simpa only [smul_eq_mul] using hu.integrable_smul_left_of_hasCompactSupport hDerivC hDerivK
    have hI₂ : Integrable (fun t => deriv φ t * weakPrimitive j t) volume := by
      have hpLoc : LocallyIntegrable (weakPrimitive j) volume := hc.locallyIntegrable
      simpa only [smul_eq_mul] using
        hpLoc.integrable_smul_left_of_hasCompactSupport hDerivC hDerivK
    simp_rw [F, mul_sub]
    rw [integral_sub hI₁ hI₂, hd φ hφ hφK, hPair, sub_self]
  obtain ⟨C, hC⟩ := locallyIntegrable_constant_of_zero_weak_derivative F hFm hF hZero
  refine ⟨C, ?_⟩
  filter_upwards [hC] with t ht
  change u t - weakPrimitive j t = C at ht
  linarith

end FermionicReservoir
