import IwaniecActualAnnularPhysical
import IwaniecActualSchwartzFourierDerivative
import Mathlib.Analysis.InnerProductSpace.Calculus
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Set Filter Metric Function Real Complex
open scoped ContDiff SchwartzMap FourierTransform ENNReal Topology RealInnerProductSpace
namespace IwaniecMartin
variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def actualPoissonFrequencyWeight (ξ : V) : ℝ := 4*Real.pi^2*‖ξ‖^2

theorem actual_poisson_frequency_weight_pos (ξ : V) (hξ : ξ≠0) : 0<actualPoissonFrequencyWeight ξ := by
  unfold actualPoissonFrequencyWeight
  have h := norm_pos_iff.mpr hξ
  positivity

theorem actual_poisson_frequency_weight_smooth : ContDiff ℝ ∞ (actualPoissonFrequencyWeight (V:=V)) := by
  exact contDiff_const.mul (contDiff_norm_sq ℝ)

def actualPoissonSpectrumFunction (g : 𝓢(V,E)) (ξ : V) : E := (actualPoissonFrequencyWeight ξ)⁻¹ • g ξ

theorem actual_poisson_spectrum_smooth (g : 𝓢(V,E)) (r : ℝ) (hr : 0<r)
    (hg : ∀ ξ,‖ξ‖≤r→g ξ=0) : ContDiff ℝ ∞ (actualPoissonSpectrumFunction g) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hz : ξ=0
  · subst ξ
    apply (contDiffAt_const (c:=(0:E))).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0:V) hr] with x hx
    have hx' : ‖x‖≤r := (by simpa [mem_ball,dist_zero_right] using hx : ‖x‖<r).le
    simp [actualPoissonSpectrumFunction,hg x hx']
  · have hW := (actual_poisson_frequency_weight_smooth (V:=V)).contDiffAt (x:=ξ)
    exact (hW.inv (actual_poisson_frequency_weight_pos ξ hz).ne').smul g.smooth'.contDiffAt

def actualPoissonSpectrum (g : 𝓢(V,E)) (r : ℝ) (hr : 0<r)
    (hK : HasCompactSupport g) (hg : ∀ ξ,‖ξ‖≤r→g ξ=0) : 𝓢(V,E) :=
  (hK.smul_left (f:=fun ξ=> (actualPoissonFrequencyWeight ξ)⁻¹)).toSchwartzMap
    (actual_poisson_spectrum_smooth g r hr hg)

theorem actual_poisson_spectrum_equation (g : 𝓢(V,E)) (r : ℝ) (hr : 0<r)
    (hK : HasCompactSupport g) (hg : ∀ ξ,‖ξ‖≤r→g ξ=0) (ξ : V) :
    actualPoissonFrequencyWeight ξ • actualPoissonSpectrum g r hr hK hg ξ=g ξ := by
  change actualPoissonFrequencyWeight ξ • ((actualPoissonFrequencyWeight ξ)⁻¹ • g ξ)=g ξ
  by_cases hz : ξ=0
  · subst ξ
    have h0 := hg 0 (by simpa using hr.le)
    simp [h0]
  · rw [smul_smul,mul_inv_cancel₀ (actual_poisson_frequency_weight_pos ξ hz).ne',one_smul]

def actualAnnularPoissonPotential (g : 𝓢(V,E)) (r : ℝ) (hr : 0<r)
    (hK : HasCompactSupport g) (hg : ∀ ξ,‖ξ‖≤r→g ξ=0) : 𝓢(V,E) :=
  (SchwartzMap.fourierTransformCLE ℂ).symm (actualPoissonSpectrum g r hr hK hg)

theorem actual_annular_poisson_frequency_equation (g : 𝓢(V,E)) (r : ℝ) (hr : 0<r)
    (hK : HasCompactSupport g) (hg : ∀ ξ,‖ξ‖≤r→g ξ=0) (ξ : V) :
    actualPoissonFrequencyWeight ξ • 𝓕 (actualAnnularPoissonPotential g r hr hK hg) ξ=g ξ := by
  change actualPoissonFrequencyWeight ξ • (SchwartzMap.fourierTransformCLE ℂ
    (actualAnnularPoissonPotential g r hr hK hg)) ξ=g ξ
  rw [actualAnnularPoissonPotential,(SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply]
  exact actual_poisson_spectrum_equation g r hr hK hg ξ

#print axioms IwaniecMartin.actual_poisson_frequency_weight_pos
#print axioms IwaniecMartin.actual_poisson_frequency_weight_smooth
#print axioms IwaniecMartin.actual_poisson_spectrum_smooth
#print axioms IwaniecMartin.actualPoissonSpectrum
#print axioms IwaniecMartin.actual_poisson_spectrum_equation
#print axioms IwaniecMartin.actual_annular_poisson_frequency_equation
end IwaniecMartin
