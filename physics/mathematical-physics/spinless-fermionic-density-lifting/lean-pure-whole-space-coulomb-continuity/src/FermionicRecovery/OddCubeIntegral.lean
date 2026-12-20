import FermionicRecovery.RelativeCubeTelescoping
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Odd cube mass from actual individual coordinate reflection comparisons
The comparisons are supplied by local weak-derivative transportation and
rectangle Fubini; here the finite telescope, exact tagged cut and charge
on the original cube are assembled. Oddness is used on the simultaneous
reflection of the actual function, and no pointwise oddness in individual
axes is imposed.
-/
open Set MeasureTheory Filter Function
open scoped BigOperators
namespace FermionicRecovery
set_option maxHeartbeats 900000

variable {m : ℕ} {Y : Type*} [MeasurableSpace Y]

private theorem prefix_reflection_measurable (k : ℕ) :
    Measurable (prefixRelativeReflection (m := m) (Y := Y) k) := by
  apply Measurable.prodMk
  · rw [measurable_pi_iff]
    intro j
    by_cases hj : j.val < k
    · simpa only [if_pos hj] using ((measurable_pi_apply j).comp measurable_fst).neg
    · simpa only [if_neg hj] using (measurable_pi_apply j).comp measurable_fst
  · exact measurable_snd

private theorem prefix_reflection_involutive (k : ℕ) :
    Function.Involutive (prefixRelativeReflection (m := m) (Y := Y) k) := by
  intro z
  apply Prod.ext
  · funext j
    by_cases hj : j.val < k <;> simp [prefixRelativeReflection,hj]
  · rfl

private def prefix_reflection_equiv (k : ℕ) : ((Fin m → ℝ) × Y) ≃ᵐ ((Fin m → ℝ) × Y) where
  toEquiv := {
    toFun := prefixRelativeReflection k
    invFun := prefixRelativeReflection k
    left_inv := prefix_reflection_involutive (m := m) (Y := Y) k
    right_inv := prefix_reflection_involutive (m := m) (Y := Y) k }
  measurable_toFun := prefix_reflection_measurable k
  measurable_invFun := prefix_reflection_measurable k

private theorem difference_pow_integrable {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} {a b : Z → ℝ} (ha : Measurable a) (hb : Measurable b)
    (ha₂ : Integrable (fun z => a z^2) μ) (hb₂ : Integrable (fun z => b z^2) μ) :
    Integrable (fun z => (a z-b z)^2) μ := by
  have hD := (ha.sub hb).pow_const 2
  apply ((ha₂.add hb₂).const_mul (2:ℝ)).mono' hD.aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    change ‖(a z-b z)^2‖ ≤ 2*(a z^2+b z^2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith only [sq_nonneg (a z+b z)]

theorem odd_cube_mass_from_coordinate_comparisons
    (ν : Measure Y) [SigmaFinite ν] (s : ℝ) (u : (Fin m → ℝ) × Y → ℝ)
    (hu : Measurable u) (hu₂ : Integrable (fun z => u z^2) ((volume : Measure (Fin m → ℝ)).prod ν))
    (hOdd : ∀ᵐ z ∂((volume : Measure (Fin m → ℝ)).prod ν), u ((fun j => -z.1 j),z.2) = -u z)
    (E : ℕ → ℝ)
    (hRef : ∀ k (hk : k < m),
      (∫ z in relativeTensorCube s, (u (oneRelativeReflection ⟨k,hk⟩ z)-u z)^2
        ∂((volume : Measure (Fin m → ℝ)).prod ν)) ≤ (4*s^2)*E k) :
    (∫ z in relativeTensorCube s, u z^2 ∂((volume : Measure (Fin m → ℝ)).prod ν)) ≤
      (m:ℝ)*s^2 * ∑ k ∈ Finset.range m, E k := by
  let μ₀ := (volume : Measure (Fin m → ℝ)).prod ν
  let μ := μ₀.restrict (relativeTensorCube s)
  let Δ (k : ℕ) (z : (Fin m → ℝ) × Y) :=
    (u (prefixRelativeReflection (k+1) z)-u (prefixRelativeReflection k z))^2
  let L (z : (Fin m → ℝ) × Y) := (u ((fun j => -z.1 j),z.2)-u z)^2
  have huI (k : ℕ) : Integrable (fun z => u (prefixRelativeReflection k z)^2) μ₀ :=
    (prefixRelativeReflection_preserving k ν).integrable_comp_of_integrable hu₂
  have hΔ (k : ℕ) : Integrable (Δ k) μ :=
    (difference_pow_integrable (hu.comp (prefix_reflection_measurable (k+1)))
      (hu.comp (prefix_reflection_measurable k)) (huI (k+1)) (huI k)).integrableOn
  have hL : Integrable L μ := by
    have hM : Integrable (fun z => (u (prefixRelativeReflection m z)-u z)^2) μ₀ :=
      difference_pow_integrable (hu.comp (prefix_reflection_measurable m)) hu (huI m) hu₂
    change Integrable L (μ₀.restrict (relativeTensorCube s))
    have hM' : IntegrableOn (fun z => (u (prefixRelativeReflection m z)-u z)^2)
        (relativeTensorCube s) μ₀ := hM.integrableOn
    simpa only [L,prefixRelativeReflection_full] using hM'
  have hPoint : ∀ᵐ z ∂μ, L z ≤ (m:ℝ)*∑ k ∈ Finset.range m, Δ k z :=
    Eventually.of_forall (full_reflection_sq_le_sum_path_sq u)
  have hArea : (∫ z, L z ∂μ) ≤ (m:ℝ)*∑ k ∈ Finset.range m, ∫ z, Δ k z ∂μ := by
    rw [← integral_finset_sum _ (fun k _ => hΔ k), ← integral_const_mul]
    exact integral_mono_ae hL ((integrable_finset_sum _ (fun k _ => hΔ k)).const_mul _) hPoint
  have hConvert (k : ℕ) (hk : k ∈ Finset.range m) :
      (∫ z, Δ k z ∂μ) ≤ (4*s^2)*E k := by
    let j : Fin m := ⟨k,Finset.mem_range.mp hk⟩
    have hP : MeasurePreserving (prefix_reflection_equiv (m := m) (Y := Y) k) μ μ :=
      prefixRelativeReflection_preserves_restricted_cube k s ν
    have hStep (z : (Fin m → ℝ) × Y) : Δ k z =
        ((u (oneRelativeReflection j ((prefix_reflection_equiv k) z))) -
          u ((prefix_reflection_equiv k) z))^2 := by
      change (u (prefixRelativeReflection (k+1) z)-u (prefixRelativeReflection k z))^2 =
        (u (oneRelativeReflection j (prefixRelativeReflection k z))-u (prefixRelativeReflection k z))^2
      rw [prefixRelativeReflection_step k j.isLt]
    simp_rw [hStep]
    exact (hP.integral_comp' (fun z => (u (oneRelativeReflection j z)-u z)^2)).le.trans
      (hRef k j.isLt)
  have hOddA : ∀ᵐ z ∂μ, L z = 4*u z^2 := by
    filter_upwards [ae_restrict_of_ae hOdd] with z hz
    change (u ((fun j => -z.1 j),z.2)-u z)^2 = 4*u z^2
    rw [hz]
    ring
  have hOddL : (∫ z, L z ∂μ) = 4*∫ z, u z^2 ∂μ :=
    (integral_congr_ae hOddA).trans (integral_const_mul _ _)
  have h4 : 4*(∫ z, u z^2 ∂μ) ≤ 4*((m:ℝ)*s^2*∑ k ∈ Finset.range m, E k) := by
    calc
      _ = ∫ z, L z ∂μ := hOddL.symm
      _ ≤ (m:ℝ)*∑ k ∈ Finset.range m, ∫ z, Δ k z ∂μ := hArea
      _ ≤ (m:ℝ)*∑ k ∈ Finset.range m, (4*s^2)*E k :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hConvert) (Nat.cast_nonneg m)
      _ = _ := by rw [← Finset.mul_sum]; ring
  linarith only [h4]

end FermionicRecovery
