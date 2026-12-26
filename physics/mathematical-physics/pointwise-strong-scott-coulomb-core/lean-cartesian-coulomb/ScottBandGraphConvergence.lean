import ScottBandPhysicalApprox
import ScottComponentKinetic

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators FourierTransform LinearPMap
variable {d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space d))
set_option maxHeartbeats 1500000

def cutInverseLp (g:Space d→H)(hg:MemLp g 2 volume)(n:ℕ):L:=
  actualFourierUnitary.symm ((spectral_cut_memLp g hg n).toLp _)

theorem cut_inverse_ae (g:Space d→H)(hg:MemLp g 2 volume)(n:ℕ):
    cutInverseLp g hg n=ᵐ[volume] 𝓕⁻ (spectralCut g n):=by
  rw [cutInverseLp,unitary_inverse_integrable _ (spectral_cut_integrable g hg n)]
  exact MemLp.coeFn_toLp _

theorem cut_inverse_tendsto (g:Space d→H)(hg:MemLp g 2 volume):
    Tendsto (cutInverseLp g hg) atTop (𝓝 (actualFourierUnitary.symm (hg.toLp _))):=by
  exact actualFourierUnitary.symm.continuous.continuousAt.tendsto.comp (spectral_cut_l2 _ hg)

def bandFirstLp (u:(actualFreeKinetic (d:=d) (H:=H)).domain)(i:Fin d)(n:ℕ):L:=
  cutInverseLp _ (first_derivative_memLp u i) n

def bandSecondLp (u:(actualFreeKinetic (d:=d) (H:=H)).domain)(i j:Fin d)(n:ℕ):L:=
  cutInverseLp _ (second_derivative_memLp u i j) n

theorem band_first_ae (u:(actualFreeKinetic (d:=d) (H:=H)).domain)(i:Fin d)(n:ℕ):
    bandFirstLp u i n=ᵐ[volume] dirDeriv (bandPhysical (u:L) n) (kineticBasis i):=by
  rw [bandFirstLp,band_first_derivative_eq]
  exact cut_inverse_ae _ _ _

theorem band_second_ae (u:(actualFreeKinetic (d:=d) (H:=H)).domain)(i j:Fin d)(n:ℕ):
    bandSecondLp u i j n=ᵐ[volume] dirDeriv (dirDeriv (bandPhysical (u:L) n) (kineticBasis j)) (kineticBasis i):=by
  rw [bandSecondLp,band_second_derivative_eq]
  exact cut_inverse_ae _ _ _

theorem band_first_l2 (u:(actualFreeKinetic (d:=d) (H:=H)).domain)(i:Fin d):
    Tendsto (bandFirstLp u i) atTop (𝓝 (spectralFirstDerivative u i)):=
  cut_inverse_tendsto _ _

theorem band_second_l2 (u:(actualFreeKinetic (d:=d) (H:=H)).domain)(i j:Fin d):
    Tendsto (bandSecondLp u i j) atTop (𝓝 (spectralSecondDerivative u i j)):=
  cut_inverse_tendsto _ _

def componentNegLap (I:Finset (Fin d))(G:Space d→H)(x:Space d):H:=
  -∑ i∈I,dirDeriv (dirDeriv G (kineticBasis i)) (kineticBasis i) x

theorem component_symbol_eq (I:Finset (Fin d))(k:Space d):
    -(∑ i∈I,derivativeWeight i k*derivativeWeight i k)=(componentWeight I k:ℂ):=by
  rw [←Finset.sum_neg_distrib]
  simp_rw [←pow_two,derivativeWeight,kineticBasis,derivMultiplier_square,EuclideanSpace.inner_basisFun_real]
  rw [←Complex.ofReal_sum,←Finset.mul_sum]
  unfold componentWeight
  congr 1
  ring

/-- All finite coordinate components, including the full Laplacian, are
actual classical derivatives of the band representatives. -/
theorem band_component_lap_eq (I:Finset (Fin d))(u:(actualFreeKinetic (d:=d) (H:=H)).domain)(n:ℕ):
    componentNegLap I (bandPhysical (u:L) n)=
      𝓕⁻ (spectralCut (fun k=>componentWeight I k • actualFourierUnitary (u:L) k) n):=by
  funext x
  unfold componentNegLap
  simp_rw [band_second_derivative_eq,Real.fourierIntegralInv_eq']
  change -(∑ i∈I,∫ k, inversePhase k x • spectralCut
    (fun k=>(derivativeWeight i k*derivativeWeight i k) • actualFourierUnitary (u:L) k) n k) = _
  rw [←integral_finset_sum I (fun i _=>inverse_kernel_integrable _
      (spectral_cut_integrable _ (second_derivative_memLp u i i) n) x),←integral_neg]
  apply integral_congr_ae
  filter_upwards [] with k
  by_cases hk:k∈spectralBand n
  · simp only [spectralCut,indicator_of_mem hk]
    change -(∑ i∈I, inversePhase k x • (derivativeWeight i k*derivativeWeight i k) • actualFourierUnitary (u:L) k)=_
    simp_rw [smul_smul]
    rw [←Finset.sum_smul,←neg_smul,←Finset.mul_sum,←mul_neg,component_symbol_eq]
    rw [show (componentWeight I k • actualFourierUnitary (u:L) k)=
      ((componentWeight I k:ℂ) • actualFourierUnitary (u:L) k) from rfl,smul_smul]
    rfl
  · simp [spectralCut,hk]

def bandComponentLp (I:Finset (Fin d))(u:(actualFreeKinetic (d:=d) (H:=H)).domain)(n:ℕ):L:=
  cutInverseLp _ (actual_component_domain I u) n

theorem band_component_ae (I:Finset (Fin d))(u:(actualFreeKinetic (d:=d) (H:=H)).domain)(n:ℕ):
    bandComponentLp I u n=ᵐ[volume] componentNegLap I (bandPhysical (u:L) n):=by
  rw [bandComponentLp,band_component_lap_eq]
  exact cut_inverse_ae _ _ _

theorem band_component_l2 (I:Finset (Fin d))(u:(actualFreeKinetic (d:=d) (H:=H)).domain):
    Tendsto (bandComponentLp I u) atTop (𝓝 (componentOnFull I u)):=
  cut_inverse_tendsto _ (actual_component_domain I u)

theorem component_full_eq (u:(actualFreeKinetic (d:=d) (H:=H)).domain):
    componentOnFull Finset.univ u=actualFreeKinetic u:=by
  apply actualFourierUnitary.injective
  apply Lp.ext
  filter_upwards [component_on_full_fourier Finset.univ u,actual_free_kinetic_fourier_graph u] with k hk hl
  rw [hk,hl,component_weight_full]

theorem band_full_lap_l2 (u:(actualFreeKinetic (d:=d) (H:=H)).domain):
    Tendsto (bandComponentLp Finset.univ u) atTop (𝓝 (actualFreeKinetic u)):=by
  rw [←component_full_eq u]
  exact band_component_l2 _ _

end
end ScottKinetic
#print axioms ScottKinetic.band_first_l2
#print axioms ScottKinetic.band_second_l2
#print axioms ScottKinetic.band_component_lap_eq
#print axioms ScottKinetic.band_component_l2
#print axioms ScottKinetic.band_full_lap_l2
