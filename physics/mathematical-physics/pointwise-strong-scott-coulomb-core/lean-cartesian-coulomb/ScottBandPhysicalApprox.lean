import ScottBandSpectralGraph
import ScottInverseDerivativeActual

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators FourierTransform
variable {d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space d))
set_option maxHeartbeats 1500000

/-- Differentiating the genuine inverse Fourier integral in a direction. -/
theorem inverse_fourier_dirDeriv (f:Space d→H)(e:Space d)(hi:Integrable f)
    (hm:Integrable (fun k=>‖k‖*‖f k‖))(x:Space d):
    dirDeriv (𝓕⁻ f) e x=𝓕⁻ (fun k=>derivMultiplier k e • f k) x:=by
  rw [dirDeriv,(inverse_hilbert_hasFDerivAt f hi hm x).fderiv]
  rw [Real.fourierIntegralInv_eq',Real.fourierIntegralInv_eq']
  change (∫ k, inversePhase k x • invDerivativeWeight f k) e =
    ∫ k, inversePhase k x • derivMultiplier k e • f k
  rw [ContinuousLinearMap.integral_apply (inverse_kernel_integrable _ (inv_weight_integrable f hi hm) x)]
  apply integral_congr_ae
  filter_upwards [] with k
  simp only [ContinuousLinearMap.smul_apply,invDerivativeWeight,ContinuousLinearMap.smulRight_apply,innerSL_apply]
  rw [show (⟪k,e⟫_ℝ • f k)=(↑⟪k,e⟫_ℝ:ℂ) • f k from rfl,smul_smul]
  simp only [derivMultiplier,smul_smul,mul_assoc]

/-- Every finite band cut has an actual C² physical representative. -/
theorem spectral_band_inverse_smooth (f:Space d→H)(h:MemLp f 2 volume)(n:ℕ):
    ContDiff ℝ 2 (𝓕⁻ (spectralCut f n)):=by
  exact inverse_contDiff_two _ (spectral_cut_integrable f h n)
    (by simpa using spectral_cut_moments f h n 1) (spectral_cut_moments f h n 2)

theorem spectral_cut_smul {𝕜:Type*} [SMulZeroClass 𝕜 H]
    (w:Space d→𝕜)(f:Space d→H)(n:ℕ):
    spectralCut (fun k=>w k • f k) n=(fun k=>w k • spectralCut f n k):=by
  funext k
  by_cases hk:k∈spectralBand n <;> simp [spectralCut,hk]

def bandPhysical (u:L)(n:ℕ):Space d→H :=𝓕⁻ (spectralCut (actualFourierUnitary u) n)

def bandPhysicalL2 (u:L)(n:ℕ):L :=
  actualFourierUnitary.symm ((spectral_cut_memLp (actualFourierUnitary u) (Lp.memLp _) n).toLp _)

theorem band_physical_memLp (u:L)(n:ℕ):MemLp (bandPhysical u n) 2 volume:=
  (inverse_hilbert_plancherel _ (spectral_cut_integrable _ (Lp.memLp _) n)
    (spectral_cut_memLp _ (Lp.memLp _) n)).1

theorem band_physical_ae (u:L)(n:ℕ):bandPhysicalL2 u n=ᵐ[volume] bandPhysical u n:=by
  rw [bandPhysicalL2,unitary_inverse_integrable _ (spectral_cut_integrable _ (Lp.memLp _) n)]
  exact (MemLp.coeFn_toLp _)

theorem band_physical_smooth (u:L)(n:ℕ):ContDiff ℝ 2 (bandPhysical u n):=
  spectral_band_inverse_smooth _ (Lp.memLp _) n

theorem band_physical_l2 (u:L):Tendsto (bandPhysicalL2 u) atTop (𝓝 u):=by
  have h:=spectral_cut_l2 (actualFourierUnitary u) (Lp.memLp _) 
  rw [Lp.toLp_coeFn] at h
  simpa [Function.comp_def,bandPhysicalL2] using
    actualFourierUnitary.symm.continuous.continuousAt.tendsto.comp h

/-- Strong L² convergence of the actual first derivative of the band
approximation, not merely a Fourier-domain formal expression. -/
theorem band_first_derivative_eq (u:(actualFreeKinetic (d:=d) (H:=H)).domain)(i:Fin d)(n:ℕ):
    dirDeriv (bandPhysical (u:L) n) (kineticBasis i)=
      𝓕⁻ (spectralCut (fun k=>derivativeWeight i k • actualFourierUnitary (u:L) k) n):=by
  funext x
  rw [bandPhysical,inverse_fourier_dirDeriv _ _ (spectral_cut_integrable _ (Lp.memLp _) n)]
  · rw [spectral_cut_smul];rfl
  · simpa using spectral_cut_moments (actualFourierUnitary (u:L)) (Lp.memLp _) n 1

theorem band_second_derivative_eq (u:(actualFreeKinetic (d:=d) (H:=H)).domain)(i j:Fin d)(n:ℕ):
    dirDeriv (dirDeriv (bandPhysical (u:L) n) (kineticBasis j)) (kineticBasis i)=
      𝓕⁻ (spectralCut (fun k=>(derivativeWeight i k*derivativeWeight j k) • actualFourierUnitary (u:L) k) n):=by
  rw [band_first_derivative_eq u j n]
  funext x
  rw [inverse_fourier_dirDeriv _ _ (spectral_cut_integrable _ (first_derivative_memLp u j) n)]
  · rw [show (fun k=>(derivativeWeight i k*derivativeWeight j k) • actualFourierUnitary (u:L) k)=
        (fun k=>derivativeWeight i k • (derivativeWeight j k • actualFourierUnitary (u:L) k)) by
        funext k;rw [mul_smul]]
    simp_rw [spectral_cut_smul];rfl
  · simpa using spectral_cut_moments _ (first_derivative_memLp u j) n 1

end
end ScottKinetic
#print axioms ScottKinetic.inverse_fourier_dirDeriv
#print axioms ScottKinetic.band_physical_smooth
#print axioms ScottKinetic.band_physical_l2
#print axioms ScottKinetic.band_first_derivative_eq
#print axioms ScottKinetic.band_second_derivative_eq
