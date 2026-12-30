import ASEP1DRankCorrectedCoefficientYoung
import ASEPActualPalmMarkedCompletedBracketL1
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 5000000
def rankCorrectedCoefficientL1 (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1):Lp ℝ 1 (palmMeasure ρ hρ hρ1):=
  (memLp_one_iff_integrable.mpr (boundedMeasurable_integrable ρ hρ hρ1 _ (rankCorrectedLineCoefficient_measurable S p R L F.1 F.2.1)
    (rankCorrectedLineBound S p R L F.2.2.1.choose) (rankCorrectedLineCoefficient_bound S p hp R L F.1 _ F.2.2.1.choose_spec))).toLp _
theorem rankCorrectedCoefficientL1_young (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R T L:ℤ) (hR:0≤R) (hT:0≤T) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F G:LineCylinderSpace) (hF:orderPhysicalSupport R F.1) (hG:orderPhysicalSupport T G.1)
    (e:ℝ) (he:0<e):
    ‖rankCorrectedCoefficientL1 S hS ρ hρ hρ1 p hp R L hR hL hZ F hF-rankCorrectedCoefficientL1 S hS ρ hρ hρ1 p hp T L hT hL hZ G hG‖≤
      e*(‖rankRawArrowVector ρ hρ hρ1 S p L hZ+lineJumpVector true ρ hρ hρ1 S hS p L hZ F‖^2+
        ‖rankRawArrowVector ρ hρ hρ1 S p L hZ+lineJumpVector true ρ hρ hρ1 S hS p L hZ G‖^2)+e⁻¹*‖lineJumpVector true ρ hρ hρ1 S hS p L hZ F-lineJumpVector true ρ hρ hρ1 S hS p L hZ G‖^2:=by
  let μ:=palmMeasure ρ hρ hρ1
  let K:=max R T
  have hK:0≤K:=hR.trans (le_max_left _ _)
  have hFK:orderPhysicalSupport K F.1:=physicalSupport_mono R K (le_max_left _ _) _ hF
  have hGK:orderPhysicalSupport K G.1:=physicalSupport_mono T K (le_max_right _ _) _ hG
  have hFG:orderPhysicalSupport K (F-G).1:=by
    intro η ξ h
    change F.1 η-G.1 η=F.1 ξ-G.1 ξ
    rw [hFK _ _ h,hGK _ _ h]
  let A:=rankCorrectedLineCoefficient S p R L F.1
  let B:=rankCorrectedLineCoefficient S p T L G.1
  let A':=rankCorrectedLineCoefficient S p K L F.1
  let B':=rankCorrectedLineCoefficient S p K L G.1
  let J:=lineArrowSquare true S p K L (F-G).1
  have heA:A=A':=funext (rankCorrectedLineCoefficient_cutoff S p R K L hR (le_max_left _ _) hZ F.1 hF)
  have heB:B=B':=funext (rankCorrectedLineCoefficient_cutoff S p T K L hT (le_max_right _ _) hZ G.1 hG)
  have hA:Integrable A μ:=boundedMeasurable_integrable ρ hρ hρ1 _ (rankCorrectedLineCoefficient_measurable S p R L F.1 F.2.1) _ (rankCorrectedLineCoefficient_bound S p hp R L F.1 _ F.2.2.1.choose_spec)
  have hB:Integrable B μ:=boundedMeasurable_integrable ρ hρ hρ1 _ (rankCorrectedLineCoefficient_measurable S p T L G.1 G.2.1) _ (rankCorrectedLineCoefficient_bound S p hp T L G.1 _ G.2.2.1.choose_spec)
  have hA':Integrable A' μ:=heA▸hA
  have hB':Integrable B' μ:=heB▸hB
  have hJ:Integrable J μ:=lineArrowSquare_integrable true ρ hρ hρ1 S p K L (F-G)
  have hC:Integrable (fun η=>e*(A' η+B' η)+e⁻¹*J η) μ:=((hA'.add hB').const_mul e).add (hJ.const_mul e⁻¹)
  unfold rankCorrectedCoefficientL1
  rw [←MemLp.toLp_sub,actualPalmRealLpOneIntegral]
  change (∫η,|A η-B η|∂μ)≤_
  rw [heA,heB]
  have hD:Integrable (fun η=>|A' η-B' η|) μ:=(hA'.sub hB').abs
  apply (integral_mono hD hC (rankCorrectedLineCoefficient_young S p hp K L F G e he)).trans_eq
  have hAB:Integrable (fun η=>A' η+B' η) μ:=hA'.add hB'
  rw [integral_add (hAB.const_mul e) (hJ.const_mul e⁻¹),integral_const_mul,integral_const_mul,integral_add hA' hB']
  unfold A' B' J
  rw [←rankCorrectedArrowVector_normSq ρ hρ hρ1 S hS p hp L K hL hK hZ F hFK,
    ←rankCorrectedArrowVector_normSq ρ hρ hρ1 S hS p hp L K hL hK hZ G hGK,
    ←lineGenerator_energyIdentity true S hS ρ hρ hρ1 p hp hpos L K hL hK hZ (F-G) hFG,
    ←lineJumpVector_normSq true ρ hρ hρ1 S hS p hp hpos L hL hZ (F-G),lineJumpVector_sub true ρ hρ hρ1 S hS p L hZ F G]
#print axioms rankCorrectedCoefficientL1_young
end
end ASEP1D
