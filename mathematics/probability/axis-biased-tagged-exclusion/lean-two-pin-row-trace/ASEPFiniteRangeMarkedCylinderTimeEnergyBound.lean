import ASEPFiniteRangeMarkedPhysicalDisplacementIdentity
import ASEPActualPalmMarkedCylinderTimeEnergyBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeMarkedEnvRealObsSquareNorm (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (F:actualPalmCylinderSupClosure) (hF:∀η,(F.1 η).im=0) (T:NNReal):
    (∫a,(asepFiniteRangeMarkedEnvRealObs D F a T)^2 ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
      ‖actualPalmSupClosureL2Map ρ hρ hρ1 F‖^2:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let f:=actualPalmSupClosureL2Map ρ hρ hρ1 F
  have H:=asepFiniteRangeMarkedEnvRealObsCovariance ρ hρ hρ1 D hD p hp hpos F hF T T
  change (∫a,asepFiniteRangeMarkedEnvRealObs D F a T*asepFiniteRangeMarkedEnvRealObs D F a T ∂μ)=asepFiniteRangeHilbertCovariance ρ hρ hρ1 D hD p hp hpos f |(T:ℝ)-(T:ℝ)| at H
  simp_rw [←pow_two,sub_self,abs_zero] at H
  unfold asepFiniteRangeHilbertCovariance at H
  rw [asepFiniteRangeHilbertSemigroupRealEq ρ hρ hρ1 D hD p hp 0 le_rfl,asepFiniteRangeHilbertSemigroupZero] at H
  have he:(inner ℂ f f).re=‖f‖^2:=inner_self_eq_norm_sq (𝕜:=ℂ) f
  rw [ContinuousLinearMap.one_apply,he] at H
  exact H

theorem asepFiniteRangeMarkedEnvTimeIntegralSquareBound (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (F:actualPalmCylinderSupClosure) (hF:∀η,(F.1 η).im=0) (T:ℝ) (hT:0≤T):
    (∫a,(asepFiniteRangeMarkedEnvTimeIntegral D F a T)^2 ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)≤
      T^2*‖actualPalmSupClosureL2Map ρ hρ hρ1 F‖^2:=by
  rw [asepFiniteRangeMarkedEnvTimeIntegralSquare ρ hρ hρ1 D hD p hp hpos F hF T hT]
  let f:=actualPalmSupClosureL2Map ρ hρ hρ1 F
  let c:=asepFiniteRangeHilbertCovariance ρ hρ hρ1 D hD p hp hpos f
  have hb:∀s:ℝ,|(∫r in 0..T,c |r-s|)|≤‖f‖^2*T:=by
    intro s
    have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=T) (C:=‖f‖^2) (f:=fun r=>c |r-s|) (fun r _=>by
      rw [Real.norm_eq_abs];exact asepFiniteRangeHilbertCovarianceBound ρ hρ hρ1 D hD p hp hpos f _ (abs_nonneg _))
    simpa [Real.norm_eq_abs,abs_of_nonneg hT] using H
  have HH:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=T) (C:=‖f‖^2*T) (f:=fun s=>∫r in 0..T,c |r-s|)
    (fun s _=>by rw [Real.norm_eq_abs];exact hb s)
  have HE:|(∫s in 0..T,∫r in 0..T,c |r-s|)|≤T^2*‖f‖^2:=by
    simpa [Real.norm_eq_abs,abs_of_nonneg hT,pow_two,mul_comm,mul_left_comm,mul_assoc] using HH
  exact (le_abs_self _).trans HE

theorem asepFiniteRangeMarkedSupIntegratedCylinderSquareBound (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (T:NNReal):
    (∫a,(asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedEnvCylinder D ρ V g) 0 T a)^2 ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)≤
      (T:ℝ)^2*‖actualPalmCylinderLp V g hg‖^2:=by
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  have H:=asepFiniteRangeMarkedEnvTimeIntegralSquareBound D hD ρ hρ hρ1 p hp hpos F hReal (T:ℝ) T.2
  rw [actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 V g hg] at H
  have he:∀a:(ASEPFiniteRangeMarkedRealTimePath D),asepFiniteRangeMarkedEnvTimeIntegral D F a (T:ℝ)=asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedEnvCylinder D ρ V g) 0 T a:=by
    intro a
    unfold asepFiniteRangeMarkedEnvTimeIntegral asepFiniteRangeMarkedSupIntegrated asepFiniteRangeMarkedEnvRealObs
    simp only [zero_add]
    apply intervalIntegral.integral_congr
    intro v _
    dsimp only
    rw [asepFiniteRangeMarkedEnvCylinderEval]
    rfl
  simp_rw [he] at H
  exact H

#print axioms asepFiniteRangeMarkedEnvRealObsSquareNorm
#print axioms asepFiniteRangeMarkedEnvTimeIntegralSquareBound
#print axioms asepFiniteRangeMarkedSupIntegratedCylinderSquareBound
end
end ASEPTwoPin
