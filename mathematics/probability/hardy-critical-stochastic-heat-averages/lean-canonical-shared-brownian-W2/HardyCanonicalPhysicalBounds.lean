import HardyCanonicalCovariance
import HardyFKFirstTime

open MeasureTheory Set Metric
namespace HardyCanonical

open HardyShortTime

/-- Raw stochastic inputs evaluated at the one canonical Brownian path law:
off-origin FK exponential moment, stopped data and heat tail. -/
structure CanonicalEstimates {d : ℕ} (μ : Measure (WienerPath d))
    (a D b C c B : ℝ) where
  law : CommonWienerLaw μ
  aPos : 0 < a
  Dnonneg : 0 ≤ D
  bNonneg : 0 ≤ b
  CN : 0 ≤ C
  cPos : 0 < c
  BN : 0 ≤ B
  actionFinite : ∀ z : Space d, z ≠ 0 → ∀ᵐ ω ∂μ, exposure a 1 z ω < ⊤
  actionIntegrable : ∀ z : Space d, z ≠ 0 → Integrable (fun ω => sameAction a 1 z ω) μ
  expIntegrable : ∀ z : Space d, z ≠ 0 →
    Integrable (fun ω => Real.exp (sameAction a 1 z ω)) μ
  groundMoment : ∀ z : Space d, z ≠ 0 → exponentialMean μ a 1 z ≤ D*(1+(‖z‖^a)⁻¹)
  heatIntegrable : ∀ z : Space d, z ≠ 0 → ∀ s ∈ Ioc (0:ℝ) 1,
    Integrable (fun w => 1/‖z+w‖^2) (heatLaw d s)
  heatTimeIntegrable : ∀ z : Space d, z ≠ 0 → IntegrableOn (physicalHeatMoment z) (Ioc (0:ℝ) 1)
  heatFar : ∀ z : Space d, 1 ≤ ‖z‖ → ∀ s ∈ Ioc (0:ℝ) 1,
    |physicalHeatMoment z s - 1/‖z‖^2| ≤ b/‖z‖^4
  hit : Space d → Set (WienerPath d)
  hitMeasurable : ∀ z, MeasurableSet (hit z)
  preAction : Space d → WienerPath d → ℝ
  postMoment : Space d → WienerPath d → ℝ
  hitLoc : Space d → WienerPath d → Space 2
  gaussLaw : Measure (Space 2)
  gaussProbability : IsProbabilityMeasure gaussLaw
  gaussianAfterHit : Space d → WienerPath d → Space 2 → Space 2
  stopped : ∀ z : Space d, max 2 (2*a) ≤ ‖z‖ →
    (∀ ω ∉ hit z, sameAction a 1 z ω ≤ 4*a^2/‖z‖^2) ∧
    (∀ ω ∈ hit z, 1 ≤ ‖hitLoc z ω‖) ∧ (∀ ω ∈ hit z, preAction z ω ≤ 1) ∧
    (∀ ω ∈ hit z, Integrable (fun γ => ‖gaussianAfterHit z ω γ‖^a) gaussLaw) ∧
    (∀ ω ∈ hit z, Integrable (fun γ => ‖hitLoc z ω + gaussianAfterHit z ω γ‖^a) gaussLaw) ∧
    (∀ ω ∈ hit z, (∫ γ, ‖gaussianAfterHit z ω γ‖^a ∂gaussLaw) ≤ B) ∧
    (∀ ω ∈ hit z, postMoment z ω =
      (‖hitLoc z ω‖^a)⁻¹*(∫ γ, ‖hitLoc z ω+gaussianAfterHit z ω γ‖^a ∂gaussLaw)) ∧
    ((∫ ω in hit z,Real.exp (sameAction a 1 z ω) ∂μ) =
      ∫ ω in hit z,Real.exp (preAction z ω)*postMoment z ω ∂μ) ∧
    IntegrableOn (fun ω => Real.exp (preAction z ω)*postMoment z ω) (hit z) μ ∧
    μ.real (hit z) ≤ C*Real.exp (-(c*‖z‖^2))

noncomputable def higherK (a D C c B : ℝ) :=
  2*D*(max 2 (2*a))^4 + 16*a^4+2*(Real.exp 1*(2^a*(1+B)))*C/c^2

noncomputable def higherMajor {d : ℕ} (a D : ℝ) (z : Space d) : ℝ := D*(1+(‖z‖^a)⁻¹)
noncomputable def firstMajor {d : ℕ} (a D : ℝ) (z : Space d) : ℝ := higherMajor a D z + a^2/‖z‖^2

theorem actual_same_family_pointwise {d : ℕ} (μ : Measure (WienerPath d)) [IsProbabilityMeasure μ]
    [NoAtoms (volume : Measure (Space d))] {a D b C c B : ℝ} (H : CanonicalEstimates μ a D b C c B) :
    (∀ z, higherKernel μ a z ≤ higherMajor a D z ∧ |firstErrorKernel μ a z| ≤ firstMajor a D z) ∧
    (∀ z : Space d, 1 ≤ ‖z‖ →
      higherKernel μ a z ≤ higherK a D C c B / ‖z‖^4 ∧ |firstErrorKernel μ a z| ≤ a^2*b/‖z‖^4) := by
  constructor
  · intro z
    by_cases hz : z = 0
    · have h0 : 0 ≤ higherMajor (d:=d) a D 0 := by have hh := H.Dnonneg; unfold higherMajor; positivity
      simpa only [higherKernel,firstErrorKernel,diagonalZero,hz,if_pos,abs_zero] using
        (show (0:ℝ) ≤ higherMajor (d:=d) a D 0 ∧ 0 ≤ firstMajor (d:=d) a D 0 from
          ⟨h0,by unfold firstMajor; positivity⟩)
    · have h := fk_kernel_local_point μ (fun ω => sameAction a 1 z ω) (fun _ => ENNReal.toReal_nonneg)
        (H.actionIntegrable z hz) (H.expIntegrable z hz) (norm_pos_iff.mpr hz)
        H.Dnonneg (H.groundMoment z hz)
      exact ⟨by simpa [higherKernel,diagonalZero,hz,fkHigher,exponentialMean,firstMean,higherMajor] using h.1.2,
        by simpa [firstErrorKernel,diagonalZero,hz,fkDiff,exponentialMean,firstMean,firstMajor,higherMajor] using h.2⟩
  · intro z hz
    have hzn : z ≠ 0 := by intro h; norm_num [h] at hz
    letI := H.gaussProbability
    have h := higher_kernel_far_and_middle μ H.gaussLaw (fun ω => sameAction a 1 z ω)
      (H.hit z) (H.hitMeasurable z) (H.preAction z) (H.postMoment z)
      (H.gaussianAfterHit z) (H.hitLoc z) H.aPos H.BN H.CN H.cPos hz H.Dnonneg
      (fun _ => ENNReal.toReal_nonneg) (H.actionIntegrable z hzn) (H.expIntegrable z hzn)
      (H.groundMoment z hzn) (H.stopped z)
    have ht := firstMean_actual_real_heat_average μ H.law a 1 z
      (H.actionFinite z hzn) (H.heatIntegrable z hzn) (H.heatTimeIntegrable z hzn)
    have hDiff := first_fk_time_adapter (norm_pos_iff.mpr hzn) H.bNonneg (physicalHeatMoment z)
      (H.heatTimeIntegrable z hzn) ht (H.heatFar z hz)
    exact ⟨by simpa [higherKernel,diagonalZero,hzn,higherKernelAt,higherK,exponentialMean,firstMean] using h,
      by simpa [firstErrorKernel,diagonalZero,hzn,fkDiff] using hDiff⟩

end HardyCanonical
