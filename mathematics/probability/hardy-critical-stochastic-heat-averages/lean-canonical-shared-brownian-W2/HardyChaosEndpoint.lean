import HardyOrderedRates
open Set MeasureTheory Metric ProbabilityTheory
open scoped NNReal
namespace HardyShortTime

noncomputable def ballCov {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (m : Measure E) (R : ℝ) (F : E → ℝ) : ℝ :=
  ∫ x in ball 0 R, ∫ y in ball 0 R,F (x-y) ∂m ∂m

theorem absolute_ballCov {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (m : Measure E) (R : ℝ) (F : E → ℝ)
    (hI : IntegrableOn (fun x => ∫ y in ball 0 R,F (x-y) ∂m) (ball 0 R) m)
    (hIabs : IntegrableOn (fun x => ∫ y in ball 0 R,|F (x-y)| ∂m) (ball 0 R) m) :
    |ballCov m R F| ≤ ballCov m R (fun z => |F z|) := by
  unfold ballCov
  refine abs_integral_le_integral_abs.trans ?_
  exact setIntegral_mono_on hI.abs hIabs isOpen_ball.measurableSet
    (fun _ _ => abs_integral_le_integral_abs)

/-- These inputs concern one deterministic covariance error kernel; in
particular neither its normalized variance bound nor Gaussian approximation
is an input. The halo bound is the local/FK and first-chaos kernel estimate. -/
structure KernelInputs {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (m : Measure E) (d : ℕ) (R P : ℝ) (F : E → ℝ) (A K : ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ F z
  local_nonneg : 0 ≤ A
  far_nonneg : 0 ≤ K
  integrable : IntegrableOn F (ball 0 (2*R)) m
  slice : ∀ x ∈ ball 0 R, IntegrableOn (fun y => F (x-y)) (ball 0 R) m
  double : IntegrableOn (fun x => ∫ y in ball 0 R,F (x-y) ∂m) (ball 0 R) m
  innerBall : (∫ z in ball 0 1,F z ∂m) ≤ A
  far : ∀ z ∈ ball 0 (2*R) \ ball 0 1, F z ≤ K/‖z‖^4
  tailInt : IntegrableOn (fun z : E => K/‖z‖^4) (ball 0 (2*R) \ ball 0 1) m
  polar : (∫ z in ball 0 (2*R) \ ball 0 1, (K/‖z‖^4) ∂m) =
      K*P*(∫ r : ℝ in (1:ℝ)..(2*R), r^((d:ℝ)-5))

noncomputable def kernelConstant (d : ℕ) (V A KP : ℝ) : ℝ :=
  V*(2*A+2*KP+KP*2^((d:ℝ)-4))

/-- Exact finite-variance W₂ rates for the actual unit-time ordered-chaos
law, conditional only on the named raw ordered-isometry and kernel inputs. -/
theorem unit_time_ordered_chaos_w2 {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (m : Measure E) [m.IsAddLeftInvariant] [m.IsNegInvariant]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) (hd : 3 ≤ d) {R V P A₀ K₀ A₁ K₁ : ℝ} (hR : 2 ≤ R)
    (hV : 0 ≤ V) (hP : 0 ≤ P)
    (hFin : m (ball 0 R) ≠ ⊤) (hVol : m.real (ball 0 R) = V*R^(d:ℝ))
    (X G : Ω → ℝ) (hX : Measurable X) (hG : Measurable G)
    {v σ : ℝ≥0} (hv : 0 < v)
    (hgauss : μ.map G = gaussianReal 0 v)
    (hg2 : Integrable (fun ω => (G ω)^2) μ)
    (hgm : (∫ ω, (G ω)^2 ∂μ) = v)
    (hrem : Integrable (fun ω => (X ω-G ω)^2) μ)
    (higher diff : E → ℝ)
    (hHigher : KernelInputs m d R P higher A₀ K₀)
    (hDiff : KernelInputs m d R P (fun z => |diff z|) A₁ K₁)
    (hDiffInt : IntegrableOn (fun x => ∫ y in ball 0 R,diff (x-y) ∂m) (ball 0 R) m)
    (hIsoHigher : (∫ ω, (X ω-G ω)^2 ∂μ) = normalization d R * ballCov m R higher)
    (hIsoFirst : (v:ℝ)-(σ:ℝ) = normalization d R * ballCov m R diff) :
    wasserstein2 (μ.map X) (gaussianReal 0 σ) ≤
      Real.sqrt (2*(kernelConstant d V A₀ (K₀*P)+kernelConstant d V A₁ (K₁*P))) *
        Real.sqrt (varianceRate d R) := by
  have hRate {F : E → ℝ} {A K : ℝ} (hF : KernelInputs m d R P F A K) :
      normalization d R * ballCov m R F ≤ kernelConstant d V A (K*P)*varianceRate d R :=
    ordered_kernel_rate m d hd hR hV hF.local_nonneg hF.far_nonneg hP F hF.nonneg
      hFin hVol hF.integrable hF.slice hF.double hF.innerBall hF.far hF.tailInt hF.polar
  have hn : 0 ≤ normalization d R := sq_nonneg _
  have hvRate := varianceRate_nonneg d hR
  have hk0 : 0 ≤ kernelConstant d V A₀ (K₀*P) := by
    have h₁ := hHigher.local_nonneg
    have h₂ := hHigher.far_nonneg
    unfold kernelConstant
    positivity
  have hk1 : 0 ≤ kernelConstant d V A₁ (K₁*P) := by
    have h₁ := hDiff.local_nonneg
    have h₂ := hDiff.far_nonneg
    unfold kernelConstant
    positivity
  apply (actual_Gaussian_coupling μ X G hX hG hv hgauss hg2 hgm hrem
    (mul_nonneg hk0 hvRate) (mul_nonneg hk1 hvRate)
    (hIsoHigher.trans_le (hRate hHigher)) ?_).trans
  · have he : 2 * (kernelConstant d V A₀ (K₀*P)*varianceRate d R +
                    kernelConstant d V A₁ (K₁*P)*varianceRate d R) =
               (2*(kernelConstant d V A₀ (K₀*P)+kernelConstant d V A₁ (K₁*P)))*varianceRate d R := by ring
    rw [he, Real.sqrt_mul (by positivity : 0 ≤ 2*(kernelConstant d V A₀ (K₀*P)+kernelConstant d V A₁ (K₁*P)))]
  · rw [hIsoFirst, abs_mul,abs_of_nonneg hn]
    exact (mul_le_mul_of_nonneg_left (absolute_ballCov m R diff hDiffInt hDiff.double) hn).trans (hRate hDiff)
end HardyShortTime
