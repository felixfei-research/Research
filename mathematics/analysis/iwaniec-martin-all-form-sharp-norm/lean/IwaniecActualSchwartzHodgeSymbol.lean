import IwaniecActualSchwartzHodgeUpper
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 130000
noncomputable section
open MeasureTheory Complex Real
open scoped SchwartzMap FourierTransform RealInnerProductSpace BigOperators ENNReal
namespace IwaniecMartin
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
local notation "S" => 𝓢(V,W)

theorem actual_fourier_schwartz_wedge (f : S) (ξ : V) :
    𝓕 (actualSchwartzExterior actualComplexExteriorWedge f) ξ=
      (2*↑Real.pi*Complex.I:ℂ) • actualComplexFrequencyWedge ξ.ofLp (𝓕 f ξ) := by
  rw [actual_fourier_schwartz_exterior,actualComplexFrequencyWedge]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  rfl

theorem actual_fourier_schwartz_contraction (f : S) (ξ : V) :
    𝓕 (actualSchwartzExterior (fun i=>(actualComplexExteriorWedge i).adjoint) f) ξ=
      (2*↑Real.pi*Complex.I:ℂ) • actualComplexFrequencyContraction ξ.ofLp (𝓕 f ξ) := by
  rw [actual_fourier_schwartz_exterior,actualComplexFrequencyContraction]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  rfl

theorem actual_fourier_schwartz_hodge_F (f : S) (ξ : V) :
    𝓕 (actualSchwartzHodgeF f) ξ=
      -(2*↑Real.pi*Complex.I:ℂ) • actualComplexFrequencyContraction ξ.ofLp (𝓕 f ξ) := by
  rw [actualSchwartzHodgeF,actual_fourier_schwartz_exterior,actualComplexFrequencyContraction]
  simp only [ContinuousLinearMap.neg_apply,smul_neg,Finset.sum_neg_distrib,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,neg_smul]
  rfl

theorem actual_fourier_schwartz_hodge_G (f : S) (ξ : V) :
    𝓕 (actualSchwartzHodgeG f) ξ=
      -(2*↑Real.pi*Complex.I:ℂ) • actualComplexFrequencyWedge ξ.ofLp (𝓕 f ξ) := by
  rw [actualSchwartzHodgeG,actual_fourier_schwartz_exterior,actualComplexFrequencyWedge]
  simp only [ContinuousLinearMap.neg_apply,smul_neg,Finset.sum_neg_distrib,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,neg_smul]
  rfl

theorem actual_fourier_schwartz_hodge_X (f : S) (ξ : V) :
    𝓕 (actualSchwartzHodgeX f) ξ=(4*↑Real.pi^2:ℂ) •
      actualComplexFrequencyWedge ξ.ofLp (actualComplexFrequencyContraction ξ.ofLp (𝓕 f ξ)) := by
  rw [actualSchwartzHodgeX,actual_fourier_schwartz_wedge,actual_fourier_schwartz_hodge_F,map_smul,← mul_smul]
  congr 1
  ring_nf
  simp [Complex.I_sq]

theorem actual_fourier_schwartz_hodge_Y (f : S) (ξ : V) :
    𝓕 (actualSchwartzHodgeY f) ξ=(4*↑Real.pi^2:ℂ) •
      actualComplexFrequencyContraction ξ.ofLp (actualComplexFrequencyWedge ξ.ofLp (𝓕 f ξ)) := by
  rw [actualSchwartzHodgeY,actual_fourier_schwartz_contraction,actual_fourier_schwartz_hodge_G,map_smul,← mul_smul]
  congr 1
  ring_nf
  simp [Complex.I_sq]

theorem actual_fourier_schwartz_hodge_difference (f : S) (ξ : V) :
    𝓕 (actualSchwartzHodgeX f-actualSchwartzHodgeY f) ξ=(4*↑Real.pi^2:ℂ) •
      (actualComplexFrequencyWedge ξ.ofLp (actualComplexFrequencyContraction ξ.ofLp (𝓕 f ξ))-
       actualComplexFrequencyContraction ξ.ofLp (actualComplexFrequencyWedge ξ.ofLp (𝓕 f ξ))) := by
  change (SchwartzMap.fourierTransformCLM ℂ (actualSchwartzHodgeX f-actualSchwartzHodgeY f)) ξ= _
  rw [map_sub,SchwartzMap.sub_apply,SchwartzMap.fourierTransformCLM_apply,SchwartzMap.fourierTransformCLM_apply,
    actual_fourier_schwartz_hodge_X,actual_fourier_schwartz_hodge_Y,smul_sub]

#print axioms IwaniecMartin.actual_fourier_schwartz_hodge_F
#print axioms IwaniecMartin.actual_fourier_schwartz_hodge_G
#print axioms IwaniecMartin.actual_fourier_schwartz_hodge_X
#print axioms IwaniecMartin.actual_fourier_schwartz_hodge_Y
#print axioms IwaniecMartin.actual_fourier_schwartz_hodge_difference
end IwaniecMartin
