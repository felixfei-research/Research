import ASEPFiniteRangeMarkedBracketFubiniBound
import ASEPFiniteRangeMarkedLocalizedDynkinSquareError
import ASEPActualPalmMarkedCylinderBracketLocalError
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeMarkedCylinderBracketLocalError (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    ∃C:ℝ,0≤C∧∀ε:ℝ,0<ε→∃K:ℝ,0≤K∧∀s d:NNReal,(d:ℝ)≤1→
      ∀B:Set (ASEPFiniteRangeMarkedRealTimePath D),@MeasurableSet _ ((asepFiniteRangeMarkedNaturalPast D) s) B→
      |(∫a in B,(asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d a)^2 ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)-
       (∫a in B,asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedCylinderBracketObs D ρ p V g) s d a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)|
        ≤ε*C*(d:ℝ)+K*(d:ℝ)^2:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
  let G:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
  let J:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V (actualCylinderSquaredCoefficient ρ (Real.sqrt (ρ*(1-ρ))) V g))
  let H:=asepFiniteRangeMarkedCylinderBracketObs D ρ p V g
  let A:= -2*(inner ℂ (actualPalmCylinderLp V g hg) (asepFiniteRangeCylinderGeneratorLp ρ D p V g hg)).re
  let R:=‖actualPalmCylinderLp V g hg‖*actualPalmCylinderUniformBound ρ (Real.sqrt (ρ*(1-ρ))) (asepFiniteRangeCylinderSupport D (asepFiniteRangeCylinderSupport D V))
    (asepFiniteRangeCylinderGenerator ρ D p (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g))
  have hR0:0≤R:=mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (actualPalmCylinderUniformBoundEval ρ _ _ _ (fun _=>false)))
  refine ⟨|A|+‖G‖^2,by positivity,fun ε hε=>?_⟩
  obtain ⟨K,hK,HK⟩:=asepFiniteRangeMarkedBracketCorrectionIntegralBound D hD ρ hρ hρ1 p hp hpos V g hg hR ε hε
  refine ⟨K+ε*R+(1+ε⁻¹)*‖G‖^2,by positivity,?_⟩
  intro s d hd B hB
  let X:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(F.1 (asepFiniteRangeMarkedJointRegularization D a (s+d))).re-(F.1 (asepFiniteRangeMarkedJointRegularization D a s)).re
  let Y:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(F.1 (asepFiniteRangeMarkedJointRegularization D a s)).re
  let I:=asepFiniteRangeMarkedSupIntegrated D G s d
  let U:=asepFiniteRangeMarkedSupIntegrated D J s d
  let W:=asepFiniteRangeMarkedSupIntegrated D H s d
  let E:=∫a in B,(asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d a)^2 ∂μ
  let X2:=∫a in B,X a^2 ∂μ
  let Q:=∫a in B,W a ∂μ
  have h1:=asepFiniteRangeMarkedLocalizedDynkinSquareError D ρ hρ hρ1 p hp hpos V g s d B ε hε
  change |E-X2|≤ε*(∫a,X a^2 ∂μ)+(1+ε⁻¹)*(d:ℝ)^2*‖G‖^2 at h1
  have h2:=asepFiniteRangeMarkedLocalizedEndpointSquareDynkin D ρ hρ hρ1 p hp hpos V g hg hR s d B hB
  change X2=(∫a in B,U a-2*Y a*I a ∂μ) at h2
  have hY:=asepFiniteRangeMarkedCylinderEndpointL2 D μ F s
  have hI:=asepFiniteRangeMarkedSupIntegratedL2 D μ G s d
  have hU:=asepFiniteRangeMarkedSupIntegratedIntegrable D μ J s d
  have hW:=asepFiniteRangeMarkedSupIntegratedIntegrable D μ H s d
  have hP:Integrable (fun a=>U a-2*Y a*I a) μ:=by simpa only [mul_assoc] using hU.sub ((hY.integrable_mul hI).const_mul 2)
  have h3:X2-Q=(∫a in B,(∫v in 0..(d:ℝ),2*((F.1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re-Y a)*(G.1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re) ∂μ):=by
    rw [h2]
    unfold Q
    rw [←integral_sub hP.integrableOn hW.integrableOn]
    exact integral_congr_ae (Eventually.of_forall fun a=>asepFiniteRangeMarkedCylinderBracketIntegratedIdentity D ρ hρ hρ1 p V g hg hR s d a)
  have h4:|X2-Q|≤ε*‖G‖^2*(d:ℝ)+K*(d:ℝ)^2:=by rw [h3];exact HK s d hd B
  have h5:=asepFiniteRangeMarkedEnvCylinderEndpointEnergyError D hD ρ hρ hρ1 p hp hpos V g hg hR s d
  change |(∫a,X a^2 ∂μ)-A*(d:ℝ)|≤R*(d:ℝ)^2 at h5
  have hX:(∫a,X a^2 ∂μ)≤|A| *(d:ℝ)+R*(d:ℝ)^2:=by
    have h6: (∫a,X a^2 ∂μ)-A*(d:ℝ)≤R*(d:ℝ)^2:=(le_abs_self _).trans h5
    have h7:A*(d:ℝ)≤|A| *(d:ℝ):=mul_le_mul_of_nonneg_right (le_abs_self A) d.2
    linarith only [h6,h7]
  change |E-Q|≤_
  calc
    _≤|E-X2|+|X2-Q|:=abs_sub_le _ _ _
    _≤ε*(∫a,X a^2 ∂μ)+(1+ε⁻¹)*(d:ℝ)^2*‖G‖^2+(ε*‖G‖^2*(d:ℝ)+K*(d:ℝ)^2):=add_le_add h1 h4
    _≤_:=by nlinarith [mul_le_mul_of_nonneg_left hX hε.le]

#print axioms asepFiniteRangeMarkedCylinderBracketLocalError
end
end ASEPTwoPin
