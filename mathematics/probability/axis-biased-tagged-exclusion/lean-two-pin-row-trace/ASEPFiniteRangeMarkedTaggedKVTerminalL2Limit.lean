import ASEPFiniteRangeMarkedKVActualCylinderMassDefect
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeMarkedTaggedKVTerminalL2LimitFromAnalytic (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (k:Fin 2) (u:ASEPFiniteRangeArrowL2 D)
    (HM:Tendsto (fun n=>actualPalmMarkedKVMass n*‖(asepFiniteRangePhysicalResolventPair D hD ρ hρ hρ1 p hp hpos (actualPalmMarkedKVMass n) (actualPalmMarkedKVMassPositive n) (asepFiniteRangeDriftCloud ρ D p k)).1‖^2) atTop (𝓝 0))
    (HU:Tendsto (fun n=>asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeActualResolventLinear ρ hρ hρ1 D hD p hp hpos (actualPalmMarkedKVMass n) (actualPalmMarkedKVMassPositive n) (asepFiniteRangeDriftCloud ρ D p k))) atTop (𝓝 u)):
    ∃(V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0),
      (∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)∧
      Tendsto (fun n=>actualPalmMarkedKVMass n*‖actualPalmCylinderLp (V n) (g n) (hg n)‖^2) atTop (𝓝 0)∧
      (∀n,‖((actualPalmMarkedKVMass n:ℝ):ℂ) • actualPalmCylinderLp (V n) (g n) (hg n)-
       asepFiniteRangeCylinderGeneratorLp ρ D p (V n) (g n) (hg n)-asepFiniteRangeDriftCloud ρ D p k‖≤
      (1+actualPalmMarkedKVMass n)*(actualPalmMarkedKVMass n)^2)∧
      Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))) atTop (𝓝 u)∧
      ∀T:NNReal,∃M:Lp ℝ 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp),
      Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n) (g n) T) atTop (𝓝 M)∧
      ‖M‖^2=(T:ℝ)*‖u‖^2∧
      inner ℝ (asepFiniteRangeMarkedAxisRawMartingaleL2Vector D ρ hρ hρ1 p hp hpos k T) M=(T:ℝ)*(inner ℂ (asepFiniteRangeRawTagArrowField ρ D p k) u).re:=by
  obtain ⟨V,g,hg,hR,hA⟩:=asepFiniteRangeTaggedKVRealCylinderSelection D hD ρ hρ hρ1 p hp hpos k
  have hu:=asepFiniteRangeTaggedKVRealCylinderArrowLimit D hD ρ hρ hρ1 p hp hpos k V g hg hA u HU
  exact ⟨V,g,hg,hR,asepFiniteRangeTaggedKVRealCylinderMassLimit D hD ρ hρ hρ1 p hp hpos k HM V g hg hA,
    asepFiniteRangeTaggedKVRealCylinderResolventDefect D hD ρ hρ hρ1 p hp hpos k V g hg hA,hu,
    fun T=>asepFiniteRangeMarkedCylinderL2ArrowLimitCovariance D hD ρ hρ hρ1 p hp hpos k V g hg hR u hu T⟩

#print axioms asepFiniteRangeMarkedTaggedKVTerminalL2LimitFromAnalytic
end
end ASEPTwoPin
