import IwaniecActualSchwartzLinearImage
import IwaniecActualGenericHodgePotentialUpper
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Complex Real
open scoped SchwartzMap FourierTransform RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {d E : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
local notation "V" => EuclideanSpace ℝ d
local notation "S" => 𝓢(V,E)

def actualSchwartzExterior (B : d→E→L[ℂ]E) (f : S) : S :=
  ∑ i,actualSchwartzLinearImage (B i) (actualSchwartzCoordinatePartial f i)

theorem actual_schwartz_exterior_apply (B : d→E→L[ℂ]E) (f : S) (x : V) :
    actualSchwartzExterior B f x=∑ i,B i (actualSchwartzCoordinatePartial f i x) := by
  change SchwartzMap.delta ℂ E x (∑ i,actualSchwartzLinearImage (B i) (actualSchwartzCoordinatePartial f i)) = _
  rw [map_sum]
  simp [actual_schwartz_linear_image_apply]

theorem actual_schwartz_coordinate_exterior (B : d→E→L[ℂ]E) (f : S) (x : d→ℝ) :
    actualCoordinateSchwartz (actualSchwartzExterior B f) x=
      actualEuclideanExteriorContinuous (fun i=>(B i).restrictScalars ℝ) (actualSchwartzC1Test f) x := by
  change actualSchwartzExterior B f (WithLp.toLp 2 x)=∑ i,B i (actualSchwartzCoordinatePartial f i (WithLp.toLp 2 x))
  exact actual_schwartz_exterior_apply B f _

theorem actual_fourier_schwartz_exterior (B : d→E→L[ℂ]E) (f : S) (ξ : V) :
    𝓕 (actualSchwartzExterior B f) ξ=(2*↑Real.pi*Complex.I:ℂ) • (∑ i,(ξ i:ℂ) • B i (𝓕 f ξ)) := by
  change SchwartzMap.delta ℂ E ξ (SchwartzMap.fourierTransformCLM ℂ (actualSchwartzExterior B f)) = _
  rw [actualSchwartzExterior,map_sum,map_sum]
  simp_rw [SchwartzMap.delta_apply,SchwartzMap.fourierTransformCLM_apply,actual_fourier_schwartz_linear_image,actualSchwartzCoordinatePartial,actual_fourier_schwartz_partial,map_smul]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [EuclideanSpace.inner_single_right]
  simp only [one_mul,starRingEnd_apply,star_trivial,← mul_smul]

#print axioms IwaniecMartin.actual_schwartz_exterior_apply
#print axioms IwaniecMartin.actual_schwartz_coordinate_exterior
#print axioms IwaniecMartin.actual_fourier_schwartz_exterior
end IwaniecMartin
