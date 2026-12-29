import ASEPFiniteRangeMarkedTaggedKVTerminalL2Limit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 8000000
theorem asepFiniteRangeActualMarkedTaggedKVTerminalL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (hU:asepFiniteRangeUnitSupport⊆D)
    (hSym:∀z,-z∈D↔z∈D) (p:ASEPFiniteRangePositiveRate D)
    (M:ℝ) (hM:∀k,|asepFiniteRangeRateMean D p.rate k|/2<M) (K C:ℝ) (hK:1≤K) (hC:0≤C)
    (hform:let c:=asepFiniteRangeMatchedRateData D hU p.rate M hM
      ∀f,asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD c f∧
      asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD c f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f)
    (hsector:let c:=asepFiniteRangeMatchedRateData D hU p.rate M hM
      let d:=asepFiniteRangeMatchedDifference D hU p.rate M hM
      let r:=asepFiniteRangeCushionRateData D hU d
      let t:=asepFiniteRangeCushionedRateData D hU d (asepFiniteRangeMatchedDifferenceOutsideNonneg D hU p.rate p.nonneg M hM)
      ∀u v:asepFiniteRangeCommonCylinderCore,
      ‖inner ℂ ((asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD t-asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD r) u) v.1‖≤
        C*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD c u‖*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD c v‖)
    (hv:∃i,asepFiniteRangeRateMean D p.rate i≠0) (k:Fin 2)
:
    ∃(u:ASEPFiniteRangeArrowL2 D) (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0),
      (∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)∧
      Tendsto (fun n=>actualPalmMarkedKVMass n*‖actualPalmCylinderLp (V n) (g n) (hg n)‖^2) atTop (𝓝 0)∧
      (∀n,‖((actualPalmMarkedKVMass n:ℝ):ℂ) • actualPalmCylinderLp (V n) (g n) (hg n)-
       asepFiniteRangeCylinderGeneratorLp ρ D p.rate (V n) (g n) (hg n)-asepFiniteRangeDriftCloud ρ D p.rate k‖≤
      (1+actualPalmMarkedKVMass n)*(actualPalmMarkedKVMass n)^2)∧
      Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p.rate p.nonneg p.positive (asepFiniteRangeMarkedCylinderGraphVector D ρ p.rate (V n) (g n) (hg n))) atTop (𝓝 u)∧
      ∀T:NNReal,∃M:Lp ℝ 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p.rate p.nonneg),
      Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p.rate p.nonneg p.positive (V n) (g n) T) atTop (𝓝 M)∧
      ‖M‖^2=(T:ℝ)*‖u‖^2∧
      inner ℝ (asepFiniteRangeMarkedAxisRawMartingaleL2Vector D ρ hρ hρ1 p.rate p.nonneg p.positive k T) M=(T:ℝ)*(inner ℂ (asepFiniteRangeRawTagArrowField ρ D p.rate k) u).re :=by
  have h0:Tendsto actualPalmMarkedKVMass atTop (𝓝 0):=actualPalmMarkedKVMassLimit.mono_right nhdsWithin_le_nhds
  obtain ⟨u,hu⟩:=asepFiniteRangeActualConditionalTaggedKVSeq ρ hρ hρ1 D hD hU hSym p M hM K C hK hC hform hsector hv k actualPalmMarkedKVMass actualPalmMarkedKVMassPositive h0
  let a:=fun n=>asepFiniteRangeActualResolventLinear ρ hρ hρ1 D hD p.rate p.nonneg p.positive (actualPalmMarkedKVMass n) (actualPalmMarkedKVMassPositive n) (asepFiniteRangeDriftCloud ρ D p.rate k)
  have Hmass:Tendsto (fun n=>actualPalmMarkedKVMass n*‖(asepFiniteRangePhysicalResolventPair D hD ρ hρ hρ1 p.rate p.nonneg p.positive (actualPalmMarkedKVMass n) (actualPalmMarkedKVMassPositive n) (asepFiniteRangeDriftCloud ρ D p.rate k)).1‖^2) atTop (𝓝 0):=by
    have H:=((continuous_fst.tendsto (0,u)).comp hu).norm.pow 2
    simp only [norm_zero,zero_pow (by norm_num:2≠0)] at H
    apply H.congr'
    filter_upwards [] with n
    change ‖(Real.sqrt (actualPalmMarkedKVMass n):ℂ)•(a n).1.1‖^2=_
    exact actualPalmMassScaledNormSq _ (actualPalmMarkedKVMassPositive n).le _
  have Harrow:Tendsto (fun n=>asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p.rate p.nonneg p.positive (a n)) atTop (𝓝 u.1):=
    (continuous_subtype_val.tendsto u).comp ((continuous_snd.tendsto (0,u)).comp hu)
  obtain ⟨V,g,hg,H⟩:=asepFiniteRangeMarkedTaggedKVTerminalL2LimitFromAnalytic D hD ρ hρ hρ1 p.rate p.nonneg p.positive k u.1 Hmass Harrow
  exact ⟨u.1,V,g,hg,H⟩
#print axioms asepFiniteRangeActualMarkedTaggedKVTerminalL2
end
end ASEPTwoPin
