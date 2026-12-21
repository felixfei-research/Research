import CriticalRange.PittSpectralCosine
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp

/-!
# Exact radial normalization of the isotropic fBM spectral energy

The constant is neither assumed nor calculated numerically. Change of
variables proves exact ray homogeneity and orthogonal invariance. The
unit-direction integral is finite and strictly positive, so the energy
has the actual normalization needed for the signed covariance identity.
-/

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace CriticalRange
noncomputable section

def pittSpectralEnergy {N : ℕ} (H : ℝ) (t : PittSpectralSpace N) : ℝ :=
  ∫ ξ, pittSpectralCosKernel H t ξ ∂(volume : Measure (PittSpectralSpace N))

theorem pitt_spectral_energy_nonneg {N : ℕ} (H : ℝ) (t : PittSpectralSpace N) :
    0 ≤ pittSpectralEnergy H t :=
  integral_nonneg (pitt_spectral_cosKernel_nonneg H t)

/-- A linear isometry preserves exactly the fixed Euclidean volume. -/
private theorem pitt_spectral_isometry_volume {N : ℕ}
    (L : PittSpectralSpace N ≃ₗᵢ[ℝ] PittSpectralSpace N) :
    MeasurePreserving L volume volume :=
  L.measurePreserving

theorem pitt_spectral_energy_isometry {N : ℕ} (H : ℝ)
    (L : PittSpectralSpace N ≃ₗᵢ[ℝ] PittSpectralSpace N) (t : PittSpectralSpace N) :
    pittSpectralEnergy H (L t) = pittSpectralEnergy H t := by
  let e : PittSpectralSpace N ≃ᵐ PittSpectralSpace N := L.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := pitt_spectral_isometry_volume L
  calc
    pittSpectralEnergy H (L t) = ∫ ξ, pittSpectralCosKernel H (L t) (L ξ) ∂volume :=
      (hmp.integral_comp' (pittSpectralCosKernel H (L t))).symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun ξ => by
        simp only [pittSpectralCosKernel, pittSpectralCosIncrement, pittSpectralAngle,
          LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map])

private theorem pitt_spectral_normed_weight_smul {N : ℕ} (H : ℝ)
    {r : ℝ} (hr : 0 < r) (ξ : PittSpectralSpace N) :
    pittSpectralWeight N H ‖r • ξ‖ =
      (r ^ ((N : ℝ) + 2 * H))⁻¹ * pittSpectralWeight N H ‖ξ‖ := by
  unfold pittSpectralWeight
  have hp : r ^ (-(N : ℝ) - 2 * H) = (r ^ ((N : ℝ) + 2 * H))⁻¹ := by
    have he : -(N : ℝ) - 2 * H = -((N : ℝ) + 2 * H) := by ring
    rw [he, Real.rpow_neg hr.le]
  rw [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg ξ), hp]

private theorem pitt_spectral_kernel_smul_left {N : ℕ} (H : ℝ)
    {r : ℝ} (hr : 0 < r) (t ξ : PittSpectralSpace N) :
    pittSpectralCosKernel H (r • t) ξ =
      r ^ ((N : ℝ) + 2 * H) * pittSpectralCosKernel H t (r • ξ) := by
  have ha : pittSpectralAngle (r • t) ξ = pittSpectralAngle t (r • ξ) := by
    simp only [pittSpectralAngle, real_inner_smul_left, real_inner_smul_right]
  unfold pittSpectralCosKernel pittSpectralCosIncrement
  rw [ha, pitt_spectral_normed_weight_smul H hr]
  have hn := (Real.rpow_pos_of_pos hr ((N : ℝ) + 2 * H)).ne'
  field_simp [hn]

theorem pitt_spectral_energy_smul_pos {N : ℕ} (H : ℝ)
    {r : ℝ} (hr : 0 < r) (t : PittSpectralSpace N) :
    pittSpectralEnergy H (r • t) = r ^ (2 * H) * pittSpectralEnergy H t := by
  have hi : (∫ ξ, pittSpectralCosKernel H t (r • ξ) ∂volume) =
      (r ^ N)⁻¹ * pittSpectralEnergy H t := by
    simpa only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, pittSpectralEnergy] using
      (MeasureTheory.Measure.integral_comp_smul_of_nonneg (volume : Measure (PittSpectralSpace N))
        (pittSpectralCosKernel H t) r (hR := hr.le))
  have hc : r ^ ((N : ℝ) + 2 * H) * (r ^ N)⁻¹ = r ^ (2 * H) := by
    rw [Real.rpow_add hr, Real.rpow_natCast, mul_comm (r ^ N), mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), mul_one]
  calc
    pittSpectralEnergy H (r • t) =
        ∫ ξ, r ^ ((N : ℝ) + 2 * H) * pittSpectralCosKernel H t (r • ξ) ∂volume := by
      exact integral_congr_ae (Eventually.of_forall (pitt_spectral_kernel_smul_left H hr t))
    _ = r ^ ((N : ℝ) + 2 * H) * ((r ^ N)⁻¹ * pittSpectralEnergy H t) := by
      rw [integral_const_mul, hi]
    _ = _ := by rw [← mul_assoc, hc]

private theorem pitt_spectral_kernel_continuousAt_off_zero {N : ℕ} (H : ℝ)
    (t : PittSpectralSpace N) {ξ : PittSpectralSpace N} (hξ : ξ ≠ 0) :
    ContinuousAt (pittSpectralCosKernel H t) ξ := by
  have hw : ContinuousAt (fun y : PittSpectralSpace N => pittSpectralWeight N H ‖y‖) ξ :=
    (Real.continuousAt_rpow_const ‖ξ‖ (-(N : ℝ) - 2 * H)
      (.inl (norm_ne_zero_iff.2 hξ))).comp continuous_norm.continuousAt
  exact (pitt_spectral_cosIncrement_continuous t).continuousAt.mul hw

theorem pitt_spectral_energy_pos_of_unit {N : ℕ} (hN : 0 < N)
    {H : ℝ} (hH₀ : 0 < H) (hH₁ : H < 1) (e : PittSpectralSpace N) (he : ‖e‖ = 1) :
    0 < pittSpectralEnergy H e := by
  let f := pittSpectralCosKernel H e
  let U : Set (PittSpectralSpace N) := {ξ | 0 < f ξ}
  have hzero : f 0 = 0 := by
    simp [f, pittSpectralCosKernel, pittSpectralCosIncrement, pittSpectralAngle]
  have hopen : IsOpen U := by
    apply isOpen_iff_mem_nhds.2
    intro ξ hξ
    have hn : ξ ≠ 0 := by
      intro h
      subst ξ
      exact (ne_of_gt (show 0 < f 0 from hξ)) hzero
    change f ⁻¹' Ioi (0 : ℝ) ∈ 𝓝 ξ
    exact (pitt_spectral_kernel_continuousAt_off_zero H e hn).preimage_mem_nhds
      (Ioi_mem_nhds (show 0 < f ξ from hξ))
  let ξ₀ : PittSpectralSpace N := (1 / 2 : ℝ) • e
  have he₀ : e ≠ 0 := by
    intro h
    subst e
    simp at he
  have hξ₀ : ξ₀ ≠ 0 := smul_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0) he₀
  have hi : inner ℝ e ξ₀ = (1 / 2 : ℝ) := by
    dsimp only [ξ₀]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have hθ : pittSpectralAngle e ξ₀ = Real.pi := by
    rw [pittSpectralAngle, hi]
    ring
  have hfpos : 0 < f ξ₀ := by
    change 0 < (2 * (1 - Real.cos (pittSpectralAngle e ξ₀))) * pittSpectralWeight N H ‖ξ₀‖
    rw [hθ, Real.cos_pi]
    exact mul_pos (by norm_num) (pitt_spectral_weight_pos N H (norm_pos_iff.2 hξ₀))
  have hsupport : U ⊆ Function.support f := fun ξ hx => ne_of_gt (show 0 < f ξ from hx)
  apply (integral_pos_iff_support_of_nonneg (pitt_spectral_cosKernel_nonneg H e)
      (pitt_spectral_cosKernel_integrable hN hH₀ hH₁ e)).2
  exact (hopen.measure_pos volume ⟨ξ₀, hfpos⟩).trans_le (measure_mono hsupport)

/-- Every vector has the same radial normalization, with its norm supplying
the exact Hurst exponent. -/
theorem pitt_spectral_energy_from_unit {N : ℕ} {H : ℝ} (hH : 0 < H)
    (e : PittSpectralSpace N) (he : ‖e‖ = 1) (t : PittSpectralSpace N) :
    pittSpectralEnergy H t = pittSpectralEnergy H e * ‖t‖ ^ (2 * H) := by
  by_cases ht : t = 0
  · subst t
    have htwo : (2 * H : ℝ) ≠ 0 := (mul_pos (by norm_num) hH).ne'
    simp [pittSpectralEnergy, pittSpectralCosKernel, pittSpectralCosIncrement,
      pittSpectralAngle, Real.zero_rpow htwo]
  · let r := ‖t‖
    have hr : 0 < r := norm_pos_iff.2 ht
    have hn : ‖t‖ = ‖r • e‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, he, mul_one]
    let L : PittSpectralSpace N ≃ₗᵢ[ℝ] PittSpectralSpace N :=
      (ℝ ∙ (t - r • e))ᗮ.reflection
    have hL : L t = r • e := Submodule.reflection_sub hn
    calc
      pittSpectralEnergy H t = pittSpectralEnergy H (L t) :=
        (pitt_spectral_energy_isometry H L t).symm
      _ = pittSpectralEnergy H (r • e) := by rw [hL]
      _ = _ := by rw [pitt_spectral_energy_smul_pos H hr, mul_comm]

theorem pitt_spectral_energy_normalizer {N : ℕ} (hN : 0 < N)
    {H : ℝ} (hH₀ : 0 < H) (hH₁ : H < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : PittSpectralSpace N,
      pittSpectralEnergy H t = A * ‖t‖ ^ (2 * H) := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  let i : Fin N := ⟨0, hN⟩
  let e := b i
  have he : ‖e‖ = 1 := b.orthonormal.norm_eq_one i
  exact ⟨pittSpectralEnergy H e, pitt_spectral_energy_pos_of_unit hN hH₀ hH₁ e he,
    pitt_spectral_energy_from_unit hH₀ e he⟩

end
end CriticalRange
