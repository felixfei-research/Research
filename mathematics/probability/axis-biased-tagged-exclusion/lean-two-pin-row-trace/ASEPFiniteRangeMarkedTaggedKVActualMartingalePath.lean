import ASEPFiniteRangeMarkedCompletedEnvJointMeasurable
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeActualMarkedTaggedKVActualMartingalePath (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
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
    (hv:∃i,asepFiniteRangeRateMean D p.rate i≠0) (k:Fin 2):
    ∃(V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
      (u:(ASEPFiniteRangeArrowL2 D)) (r:ℕ→ℕ),
      StrictMono r∧
      let M:=asepFiniteRangeMarkedCompletedEnvMartingale D ρ p.rate V g r
      let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p.rate p.nonneg
      (∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)∧
      Tendsto (fun n=>actualPalmMarkedKVMass n*‖actualPalmCylinderLp (V n) (g n) (hg n)‖^2) atTop (𝓝 0)∧
      (∀n,‖((actualPalmMarkedKVMass n:ℝ):ℂ) • actualPalmCylinderLp (V n) (g n) (hg n)-
       asepFiniteRangeCylinderGeneratorLp ρ D p.rate (V n) (g n) (hg n)-asepFiniteRangeDriftCloud ρ D p.rate k‖≤
        (1+actualPalmMarkedKVMass n)*(actualPalmMarkedKVMass n)^2)∧
      Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p.rate p.nonneg p.positive (asepFiniteRangeMarkedCylinderGraphVector D ρ p.rate (V n) (g n) (hg n))) atTop (𝓝 u)∧
      Measurable (fun z:(ASEPFiniteRangeMarkedRealTimePath D)×NNReal=>M z.2 z.1)∧
      (∀t,@StronglyMeasurable (ASEPFiniteRangeMarkedRealTimePath D) ℝ _ (asepFiniteRangeMarkedNaturalPast D t) (M t))∧
      (∀t,∃hG:MemLp (M t) 2 μ,
        Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p.rate p.nonneg p.positive (V n) (g n) t) atTop (𝓝 (hG.toLp (M t)))∧
        ‖hG.toLp (M t)‖^2=(t:ℝ)*‖u‖^2∧
        ‖asepFiniteRangeMarkedAxisRawMartingaleL2Vector D ρ hρ hρ1 p.rate p.nonneg p.positive k t+hG.toLp (M t)‖^2=
          (t:ℝ)*‖asepFiniteRangeRawTagArrowField ρ D p.rate k+u‖^2)∧
      (∀s t:NNReal,s≤t→∀B:Set (ASEPFiniteRangeMarkedRealTimePath D),@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D s) B→
        (∫a in B,M t a ∂μ)=∫a in B,M s a ∂μ)∧
      ∀ᵐa∂μ,
        (∀T:NNReal,∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀t≤T,
          |asepFiniteRangeMarkedEnvMartingale D ρ p.rate (V (r n)) (g (r n)) t a-M t a|≤ε)∧
        (∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[≥] t) (𝓝 (M t.toNNReal a)))∧
        (∀t:ℝ,0<t→∃L:ℝ,Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[<] t) (𝓝 L)):=by
  obtain ⟨u,V,g,hg,hR,hMass,hDef,hGrad,_⟩:=asepFiniteRangeActualMarkedTaggedKVTerminalL2 ρ hρ hρ1 D hD hU hSym p M hM K C hK hC hform hsector hv k
  obtain ⟨r,hr,hAd,hL,hM,hA⟩:=asepFiniteRangeMarkedCompletedEnvMartingaleActual D hD ρ hρ hρ1 p.rate p.nonneg p.positive V g hg hR k u hGrad
  refine ⟨V,g,hg,u,r,hr,hR,hMass,hDef,hGrad,asepFiniteRangeMarkedCompletedEnvMartingaleJointMeasurable D ρ p.rate V g r,hAd,hL,hM,?_⟩
  filter_upwards [hA,asepFiniteRangeMarkedCompletedEnvCadlagAE D ρ hρ hρ1 p.rate p.nonneg p.positive V g r hA] with a ha hc
  exact ⟨ha,hc⟩

#print axioms asepFiniteRangeActualMarkedTaggedKVActualMartingalePath
end
end ASEPTwoPin
