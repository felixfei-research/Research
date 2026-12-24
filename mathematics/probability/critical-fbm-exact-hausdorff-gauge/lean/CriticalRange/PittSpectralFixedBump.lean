import CriticalRange.PittSpectralCosine
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.FourierSchwartz

/-!
# A fixed actual spectral test bump for the finite Pitt estimate

Compact support in the half unit ball and value one at zero are proved
for the same chosen smooth bump. Its Fourier transform is literal with
Mathlib's signed, self-dual Euclidean normalization.
-/

open Set MeasureTheory
open scoped FourierTransform RealInnerProductSpace ContDiff

namespace CriticalRange
noncomputable section

private def pittSpectralRealBump (N : ℕ) : ContDiffBump (0 : PittSpectralSpace N) :=
  ⟨1/4, 1/2, by norm_num, by norm_num⟩

def pittSpectralBump (N : ℕ) : SchwartzMap (PittSpectralSpace N) ℂ := by
  let b := pittSpectralRealBump N
  let f : PittSpectralSpace N → ℂ := fun x => (b x : ℂ)
  have h1 : HasCompactSupport f := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have h2 : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp b.contDiff
  exact h1.toSchwartzMap h2

theorem pitt_spectral_bump_zero (N : ℕ) : pittSpectralBump N 0 = 1 := by
  change ((pittSpectralRealBump N 0 : ℝ) : ℂ) = 1
  have h : (0 : PittSpectralSpace N) ∈ Metric.closedBall 0 (pittSpectralRealBump N).rIn :=
    Metric.mem_closedBall_self (pittSpectralRealBump N).rIn_pos.le
  rw [(pittSpectralRealBump N).one_of_mem_closedBall h, Complex.ofReal_one]

theorem pitt_spectral_bump_vanishes {N : ℕ} (x : PittSpectralSpace N) (hx : 1 ≤ ‖x‖) :
    pittSpectralBump N x = 0 := by
  change ((pittSpectralRealBump N x : ℝ) : ℂ) = 0
  have h : (pittSpectralRealBump N).rOut ≤ dist x 0 := by
    change (1/2 : ℝ) ≤ dist x 0
    rw [dist_zero_right]
    exact (by norm_num : (1/2 : ℝ) ≤ 1).trans hx
  rw [(pittSpectralRealBump N).zero_of_le_dist h, Complex.ofReal_zero]

def pittSpectralBumpFourier (N : ℕ) : SchwartzMap (PittSpectralSpace N) ℂ :=
  SchwartzMap.fourierTransformCLM ℂ (pittSpectralBump N)

theorem pitt_spectral_phase_continuous {N : ℕ} (u : PittSpectralSpace N) :
    Continuous (pittSpectralPhase u) := by
  have h : Continuous (pittSpectralAngle u) :=
    continuous_const.mul (continuous_const.inner continuous_id)
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp h).mul continuous_const)

theorem pitt_spectral_phase_norm {N : ℕ} (u ξ : PittSpectralSpace N) :
    ‖pittSpectralPhase u ξ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem pitt_spectral_phase_mul_bumpFourier_integrable {N : ℕ} (u : PittSpectralSpace N) :
    Integrable (fun ξ => pittSpectralPhase u ξ * pittSpectralBumpFourier N ξ)
      (volume : Measure (PittSpectralSpace N)) := by
  apply (pittSpectralBumpFourier N).integrable.mono
  · exact ((pitt_spectral_phase_continuous u).mul
      (pittSpectralBumpFourier N).continuous).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun ξ => by
      rw [norm_mul, pitt_spectral_phase_norm, one_mul])

/-- The positive sign of the literal phase is that of inversion. -/
theorem pitt_spectral_bump_inverse_fourier {N : ℕ} (u : PittSpectralSpace N) :
    (∫ ξ, pittSpectralPhase u ξ * pittSpectralBumpFourier N ξ ∂volume) =
      pittSpectralBump N u := by
  let f := pittSpectralBump N
  let g := pittSpectralBumpFourier N
  have hi : 𝓕⁻ (g : PittSpectralSpace N → ℂ) u = f u :=
    congrFun (Continuous.fourier_inversion f.continuous f.integrable g.integrable) u
  rw [Real.fourierIntegralInv_eq'] at hi
  calc
    (∫ ξ, pittSpectralPhase u ξ * g ξ ∂volume) =
        ∫ ξ, Complex.exp ((↑(2 * Real.pi * inner ℝ ξ u) * Complex.I)) • g ξ ∂volume := by
      refine integral_congr_ae (Filter.Eventually.of_forall ?_)
      intro ξ
      change Complex.exp (((2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * Complex.I) * g ξ =
        Complex.exp (((2 * Real.pi * inner ℝ ξ u : ℝ) : ℂ) * Complex.I) • g ξ
      rw [real_inner_comm u ξ, smul_eq_mul]
    _ = _ := hi

/-- This reciprocal-weight square norm is genuine and finite. It
depends on N,H but not on the residual points or coefficients. -/
def pittSpectralTestDualIntegrand (N : ℕ) (H : ℝ) (ξ : PittSpectralSpace N) : ℝ :=
  ‖pittSpectralBumpFourier N ξ‖ ^ 2 * ‖ξ‖ ^ ((N : ℝ) + 2*H)

theorem pitt_spectral_testDual_nonneg (N : ℕ) (H : ℝ) (ξ : PittSpectralSpace N) :
    0 ≤ pittSpectralTestDualIntegrand N H ξ :=
  mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

theorem pitt_spectral_testDual_integrable (N : ℕ) {H : ℝ}
    (hH₀ : 0 < H) (hH₁ : H < 1) :
    Integrable (pittSpectralTestDualIntegrand N H)
      (volume : Measure (PittSpectralSpace N)) := by
  let g := pittSpectralBumpFourier N
  let C : ℝ := (SchwartzMap.seminorm ℂ 0 0) g
  let vol : Measure (PittSpectralSpace N) := volume
  have hh : 0 ≤ (N : ℝ) + 2*H := by positivity
  have h0 : Integrable (fun ξ => ‖g ξ‖) vol := g.integrable.norm
  have h1 : Integrable (fun ξ => ‖ξ‖ ^ (N+2) * ‖g ξ‖) vol :=
    g.integrable_pow_mul vol (N+2)
  have hd : Integrable (fun ξ => C * (‖g ξ‖ + ‖ξ‖ ^ (N+2) * ‖g ξ‖)) vol :=
    (h0.add h1).const_mul C
  have hc : Continuous (pittSpectralTestDualIntegrand N H) :=
    (g.continuous.norm.pow 2).mul ((Real.continuous_rpow_const hh).comp continuous_norm)
  apply hd.mono' hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun ξ => by
    have hgb : ‖g ξ‖ ≤ C := SchwartzMap.norm_le_seminorm ℂ g ξ
    have hR : ‖ξ‖ ^ ((N : ℝ)+2*H) ≤ 1 + ‖ξ‖^(N+2) := by
      by_cases hr : ‖ξ‖ ≤ 1
      · have hR' := Real.rpow_le_rpow (norm_nonneg ξ) hr hh
        rw [Real.one_rpow] at hR'
        exact hR'.trans (le_add_of_nonneg_right (pow_nonneg (norm_nonneg ξ) _))
      · have hr' : 1 ≤ ‖ξ‖ := le_of_not_ge hr
        have he : (N : ℝ)+2*H ≤ ((N+2 : ℕ) : ℝ) := by
          push_cast
          linarith
        have hR' := Real.rpow_le_rpow_of_exponent_le hr' he
        rw [Real.rpow_natCast] at hR'
        exact hR'.trans (le_add_of_nonneg_left zero_le_one)
    rw [Real.norm_of_nonneg (pitt_spectral_testDual_nonneg N H ξ)]
    change ‖g ξ‖^2 * ‖ξ‖^((N:ℝ)+2*H) ≤ C * (‖g ξ‖ + ‖ξ‖^(N+2)*‖g ξ‖)
    calc
      _ ≤ ‖g ξ‖^2 * (1+‖ξ‖^(N+2)) := mul_le_mul_of_nonneg_left hR (sq_nonneg _)
      _ = ‖g ξ‖ * (‖g ξ‖ + ‖ξ‖^(N+2)*‖g ξ‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hgb (by positivity))

end
end CriticalRange
