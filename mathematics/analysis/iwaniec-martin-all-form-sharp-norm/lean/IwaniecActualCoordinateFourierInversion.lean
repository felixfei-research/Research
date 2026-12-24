import IwaniecActualComplexFourierHodge
import Mathlib.Analysis.Fourier.Inversion

/-! The literal coordinate exponential transform is precisely Mathlib's
Fourier integral on the actual Euclidean Hilbert domain. The canonical
measure-preserving coordinate equivalence and the actual inner product
identify its phase; Fourier inversion gives uniqueness on the usual
continuous integrable class. -/
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 130000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped FourierTransform RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {n : ℕ}
local notation "d" => Fin (n+1)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def actualCoordinateFourier (f : (d→ℝ)→E) (ξ : d→ℝ) : E :=
  ∫ x,Complex.exp (-↑(actualFourierPhase ξ x)*Complex.I) • f x

theorem actual_euclidean_inner_coordinate (x ξ : d→ℝ) :
    inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ d) (WithLp.toLp 2 ξ)=∑ j,ξ j*x j := by
  rw [PiLp.inner_apply]
  change (∑ j, ξ j * x j) = _
  rfl

theorem actual_coordinate_Fourier_eq (f : (d→ℝ)→E) (ξ : d→ℝ) :
    Real.fourierIntegral (fun x : EuclideanSpace ℝ d=>f x.ofLp) (WithLp.toLp 2 ξ)=
      actualCoordinateFourier f ξ := by
  rw [Real.fourierIntegral_eq']
  let e := EuclideanSpace.measurableEquiv d
  have hMP := EuclideanSpace.volume_preserving_measurableEquiv d
  have h := hMP.integral_comp e.measurableEmbedding
    (fun x : d→ℝ=>Complex.exp (-↑(actualFourierPhase ξ x)*Complex.I) • f x)
  change (∫ x : EuclideanSpace ℝ d,Complex.exp (-↑(actualFourierPhase ξ x.ofLp)*Complex.I) • f x.ofLp)=
    actualCoordinateFourier f ξ at h
  rw [←h]
  apply integral_congr_ae
  filter_upwards [] with x
  congr 2
  have h' : inner ℝ x (WithLp.toLp 2 ξ : EuclideanSpace ℝ d)=∑ j,ξ j*x.ofLp j := by
    exact actual_euclidean_inner_coordinate x.ofLp ξ
  rw [h',actualFourierPhase]
  push_cast
  ring

theorem actual_coordinate_Fourier_zero_injective (f : (d→ℝ)→E)
    (hf : Continuous f) (hI : Integrable f)
    (hz : ∀ ξ,actualCoordinateFourier f ξ=0) : f=0 := by
  let g (x : EuclideanSpace ℝ d) := f x.ofLp
  have hMP := EuclideanSpace.volume_preserving_measurableEquiv d
  have hIg : Integrable g := hMP.integrable_comp_of_integrable hI
  have hCg : Continuous g := hf.comp (EuclideanSpace.equiv d ℝ).continuous
  have hF : Real.fourierIntegral g=0 := by
    funext ξ
    change Real.fourierIntegral g ξ=0
    exact (actual_coordinate_Fourier_eq f ξ.ofLp).trans (hz ξ.ofLp)
  have hFI : Integrable (Real.fourierIntegral g) := by rw [hF]; exact integrable_zero _ _ _
  have hInv := hCg.fourier_inversion hIg hFI
  rw [hF] at hInv
  have hZero : Real.fourierIntegralInv (0 : EuclideanSpace ℝ d→E)=0 := by
    funext x
    rw [Real.fourierIntegralInv_eq]
    simp
  rw [hZero] at hInv
  funext x
  exact (congrFun hInv (WithLp.toLp 2 x)).symm

theorem actual_coordinate_Fourier_sub (f g : (d→ℝ)→E) (ξ : d→ℝ)
    (hf : Integrable f) (hg : Integrable g) :
    actualCoordinateFourier (fun x=>f x-g x) ξ=
      actualCoordinateFourier f ξ-actualCoordinateFourier g ξ := by
  unfold actualCoordinateFourier
  simp_rw [smul_sub]
  apply integral_sub
  · apply hf.norm.mono'
    · exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (actual_Fourier_phase_continuous ξ)).neg.mul continuous_const)).aestronglyMeasurable.smul hf.aestronglyMeasurable
    · filter_upwards [] with x
      rw [norm_smul,Complex.norm_exp]
      simp [Complex.mul_re]
  · apply hg.norm.mono'
    · exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (actual_Fourier_phase_continuous ξ)).neg.mul continuous_const)).aestronglyMeasurable.smul hg.aestronglyMeasurable
    · filter_upwards [] with x
      rw [norm_smul,Complex.norm_exp]
      simp [Complex.mul_re]

theorem actual_coordinate_Fourier_injective (f g : (d→ℝ)→E)
    (hf : Continuous f) (hg : Continuous g) (hI : Integrable f) (hJ : Integrable g)
    (hEq : ∀ ξ,actualCoordinateFourier f ξ=actualCoordinateFourier g ξ) :
    f=g := by
  have h0 := actual_coordinate_Fourier_zero_injective (fun x=>f x-g x) (hf.sub hg) (hI.sub hJ)
    (fun ξ=>by rw [actual_coordinate_Fourier_sub f g ξ hI hJ,hEq ξ,sub_self])
  funext x
  exact sub_eq_zero.mp (congrFun h0 x)

#print axioms IwaniecMartin.actual_euclidean_inner_coordinate
#print axioms IwaniecMartin.actual_coordinate_Fourier_eq
#print axioms IwaniecMartin.actual_coordinate_Fourier_zero_injective
#print axioms IwaniecMartin.actual_coordinate_Fourier_injective
end IwaniecMartin
