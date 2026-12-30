import IwaniecActualHodgeL2Operator
import IwaniecActualLpFourierWitness
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
open MeasureTheory Filter Set Complex Real
open scoped SchwartzMap FourierTransform BigOperators ENNReal
namespace IwaniecMartin
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
local notation "S" => 𝓢(V,W)

def actualAnnularHodgeOutput (g:S) (r:ℝ) (hr:0<r) (hK:HasCompactSupport g)
    (hg:∀ ξ,‖ξ‖≤r→g ξ=0) : S :=
  actualSchwartzHodgeX (actualAnnularPoissonPotential g r hr hK hg) -
  actualSchwartzHodgeY (actualAnnularPoissonPotential g r hr hK hg)

theorem actual_frequency_square_norm (ξ:V) : actualFrequencySquare ξ.ofLp=‖ξ‖^2 := by
  rw [actualFrequencySquare,EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs,sq_abs]

theorem actual_annular_hodge_output_fourier (g:S) (r:ℝ) (hr:0<r) (hK:HasCompactSupport g)
    (hg:∀ ξ,‖ξ‖≤r→g ξ=0) (ξ:V) :
    𝓕 (actualAnnularHodgeOutput g r hr hK hg) ξ=actualHodgeFrequency ξ (g ξ) := by
  let P:=actualAnnularPoissonPotential g r hr hK hg
  have hP : 𝓕 P ξ=actualPoissonSpectrum g r hr hK hg ξ := by
    change (SchwartzMap.fourierTransformCLE ℂ P) ξ=_
    simp [P,actualAnnularPoissonPotential]
  rw [actualAnnularHodgeOutput,actual_fourier_schwartz_hodge_difference]
  change _ • (actualComplexFrequencyWedge ξ.ofLp (actualComplexFrequencyContraction ξ.ofLp (𝓕 P ξ))-
      actualComplexFrequencyContraction ξ.ofLp (actualComplexFrequencyWedge ξ.ofLp (𝓕 P ξ)))=_
  rw [hP]
  change (4*↑Real.pi^2:ℂ) •
    (actualComplexFrequencyWedge ξ.ofLp (actualComplexFrequencyContraction ξ.ofLp ((actualPoissonFrequencyWeight ξ)⁻¹ • g ξ))-
     actualComplexFrequencyContraction ξ.ofLp (actualComplexFrequencyWedge ξ.ofLp ((actualPoissonFrequencyWeight ξ)⁻¹ • g ξ)))=_
  rw [actualHodgeFrequency,actualLiteralComplexHodgeSymbol]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply]
  by_cases hz:ξ=0
  · subst ξ
    simp [hg 0 (by simpa using hr.le)]
  · have hn:‖ξ‖≠0 := norm_ne_zero_iff.mpr hz
    have hp:Real.pi≠0 := Real.pi_ne_zero
    simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul, ← smul_sub,smul_smul]
    congr 1
    rw [actual_frequency_square_norm,actualPoissonFrequencyWeight]
    push_cast
    field_simp <;> rfl

theorem actual_annular_hodge_L2_action (g:S) (r:ℝ) (hr:0<r) (hK:HasCompactSupport g)
    (hg:∀ ξ,‖ξ‖≤r→g ξ=0) :
    actualHodgeL2 (((SchwartzMap.fourierTransformCLE ℂ).symm g).toLp 2 volume)=
      (actualAnnularHodgeOutput g r hr hK hg).toLp 2 volume := by
  apply actualL2Fourier.injective
  apply Lp.ext
  have h1 := actual_hodge_L2_frequency_action (((SchwartzMap.fourierTransformCLE ℂ).symm g).toLp 2 volume)
  rw [actual_L2Fourier_schwartz] at h1
  change _=ᵐ[volume] (fun ξ=>actualHodgeFrequency ξ (((SchwartzMap.fourierTransformCLE ℂ
    ((SchwartzMap.fourierTransformCLE ℂ).symm g)).toLp 2 volume) ξ)) at h1
  rw [(SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply] at h1
  rw [actual_L2Fourier_schwartz]
  filter_upwards [h1,SchwartzMap.coeFn_toLp g 2 volume,
    SchwartzMap.coeFn_toLp (SchwartzMap.fourierTransformCLM ℂ (actualAnnularHodgeOutput g r hr hK hg)) 2 volume] with ξ h1 h2 h3
  rw [h1,h2,h3]
  exact (actual_annular_hodge_output_fourier g r hr hK hg ξ).symm

theorem actual_annular_hodge_integral_upper (g:S) (r:ℝ) (hr:0<r) (hK:HasCompactSupport g)
    (hg:∀ ξ,‖ξ‖≤r→g ξ=0) (p:ℝ) (hp:2<p) :
    (∫ x:V,‖actualAnnularHodgeOutput g r hr hK hg x‖^p)^(1/p)≤
      (p-1)*(∫ x:V,‖(SchwartzMap.fourierTransformCLE ℂ).symm g x‖^p)^(1/p) := by
  have h:=actual_schwartz_hodge_upper (actualAnnularPoissonPotential g r hr hK hg) p hp
  rw [actual_annular_poisson_laplacian] at h
  exact h

#print axioms IwaniecMartin.actual_frequency_square_norm
#print axioms IwaniecMartin.actual_annular_hodge_output_fourier
#print axioms IwaniecMartin.actual_annular_hodge_L2_action
#print axioms IwaniecMartin.actual_annular_hodge_integral_upper
end IwaniecMartin
