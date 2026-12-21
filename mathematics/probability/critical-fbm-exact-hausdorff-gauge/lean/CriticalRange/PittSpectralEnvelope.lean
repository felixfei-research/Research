import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Radial spectral integrability for finite Pitt SLND

This is a deterministic first leaf. It proves integrability of the actual
spectral envelope for the isotropic increment kernel, not the covariance
identity or the Pitt inequality itself.
-/

open Set MeasureTheory

namespace CriticalRange
noncomputable section

abbrev PittSpectralSpace (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- The unnormalized radial spectral density; its value at frequency zero
has no effect on the Euclidean Haar integral. -/
def pittSpectralWeight (N : ℕ) (H r : ℝ) : ℝ :=
  r ^ (-(N : ℝ) - 2 * H)

/-- Both the low-frequency cancellation and the high-frequency tail are
retained, with no cutoff parameter in the final statement. -/
def pittSpectralEnvelope (N : ℕ) (H r : ℝ) : ℝ :=
  min (r ^ (2 : ℕ)) 1 * pittSpectralWeight N H r

theorem pitt_spectral_weight_nonneg (N : ℕ) (H : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ pittSpectralWeight N H r :=
  Real.rpow_nonneg hr _

theorem pitt_spectral_weight_pos (N : ℕ) (H : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < pittSpectralWeight N H r :=
  Real.rpow_pos_of_pos hr _

theorem pitt_spectral_envelope_nonneg (N : ℕ) (H : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ pittSpectralEnvelope N H r :=
  mul_nonneg (le_min (sq_nonneg r) zero_le_one) (pitt_spectral_weight_nonneg N H hr)

private theorem pitt_cast_dimension_sub_one {N : ℕ} (hN : 0 < N) :
    (((N - 1 : ℕ) : ℝ)) = (N : ℝ) - 1 := by
  rw [Nat.cast_sub (show 1 ≤ N from hN), Nat.cast_one]

private theorem pitt_spectral_radial_small {N : ℕ} (hN : 0 < N)
    (H : ℝ) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    r ^ (N - 1) * pittSpectralEnvelope N H r = r ^ (1 - 2 * H) := by
  have hsquare : r ^ (2 : ℕ) ≤ (1 : ℝ) := by
    simpa only [one_pow] using pow_le_pow_left₀ hr.le hr₁ (2 : ℕ)
  calc
    _ = r ^ (N - 1) * (r ^ (2 : ℕ) * r ^ (-(N : ℝ) - 2 * H)) := by
      rw [pittSpectralEnvelope, min_eq_left hsquare, pittSpectralWeight]
    _ = r ^ (((N - 1 : ℕ) : ℝ)) * (r ^ (2 : ℝ) * r ^ (-(N : ℝ) - 2 * H)) := by
      simp only [Real.rpow_natCast, Real.rpow_ofNat]
    _ = r ^ ((((N - 1 : ℕ) : ℝ)) + (2 + (-(N : ℝ) - 2 * H))) := by
      simp only [Real.rpow_add hr]
    _ = _ := by
      have h : (((N - 1 : ℕ) : ℝ)) + (2 + (-(N : ℝ) - 2 * H)) = 1 - 2 * H := by
        rw [pitt_cast_dimension_sub_one hN]
        ring
      rw [h]

private theorem pitt_spectral_radial_large {N : ℕ} (hN : 0 < N)
    (H : ℝ) {r : ℝ} (hr₁ : 1 < r) :
    r ^ (N - 1) * pittSpectralEnvelope N H r = r ^ (-1 - 2 * H) := by
  have hr : 0 < r := zero_lt_one.trans hr₁
  have hsquare : (1 : ℝ) ≤ r ^ (2 : ℕ) := one_le_pow₀ hr₁.le
  calc
    _ = r ^ (N - 1) * r ^ (-(N : ℝ) - 2 * H) := by
      rw [pittSpectralEnvelope, min_eq_right hsquare, one_mul, pittSpectralWeight]
    _ = r ^ ((((N - 1 : ℕ) : ℝ)) + (-(N : ℝ) - 2 * H)) := by
      rw [Real.rpow_add hr, Real.rpow_natCast]
    _ = _ := by
      have h : (((N - 1 : ℕ) : ℝ)) + (-(N : ℝ) - 2 * H) = -1 - 2 * H := by
        rw [pitt_cast_dimension_sub_one hN]
        ring
      rw [h]

/-- The polar-coordinate radial density has integrable powers at zero and
infinity, with the two strict Hurst inequalities used at opposite ends. -/
theorem pitt_spectral_radial_integrable {N : ℕ} (hN : 0 < N)
    {H : ℝ} (hH₀ : 0 < H) (hH₁ : H < 1) :
    IntegrableOn (fun r : ℝ => r ^ (N - 1) * pittSpectralEnvelope N H r)
      (Ioi (0 : ℝ)) volume := by
  let g : ℝ → ℝ := fun r => r ^ (N - 1) * pittSpectralEnvelope N H r
  have hin : IntervalIntegrable (fun r : ℝ => r ^ (1 - 2 * H)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hsmall : IntegrableOn g (Ioc (0 : ℝ) 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hin).congr_fun
      (fun _ hr => (pitt_spectral_radial_small hN H hr.1 hr.2).symm) measurableSet_Ioc
  have hout : IntegrableOn (fun r : ℝ => r ^ (-1 - 2 * H)) (Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hlarge : IntegrableOn g (Ioi (1 : ℝ)) volume :=
    hout.congr_fun (fun _ hr => (pitt_spectral_radial_large hN H hr).symm) measurableSet_Ioi
  change IntegrableOn g (Ioi (0 : ℝ)) volume
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 from zero_le_one)]
  exact hsmall.union hlarge

/-- The exact untruncated spectral envelope in isotropic Euclidean
parameter space. No process law, covariance, or predecessor proof is
an input. -/
theorem pitt_spectral_envelope_integrable {N : ℕ} (hN : 0 < N)
    {H : ℝ} (hH₀ : 0 < H) (hH₁ : H < 1) :
    Integrable (fun ξ : PittSpectralSpace N => pittSpectralEnvelope N H ‖ξ‖)
      (volume : Measure (PittSpectralSpace N)) := by
  letI : Nontrivial (PittSpectralSpace N) :=
    Module.nontrivial_of_finrank_pos (R := ℝ)
      (by simpa only [finrank_euclideanSpace, Fintype.card_fin] using hN)
  refine (integrable_fun_norm_addHaar (volume : Measure (PittSpectralSpace N))
    (f := pittSpectralEnvelope N H)).2 ?_
  simpa only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
    using pitt_spectral_radial_integrable hN hH₀ hH₁

end
end CriticalRange
