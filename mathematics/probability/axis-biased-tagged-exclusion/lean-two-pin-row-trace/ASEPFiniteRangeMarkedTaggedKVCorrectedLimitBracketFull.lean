import ASEPFiniteRangeMarkedCompletedBracketScalingL1
import ASEPActualPalmMarkedBracketUniformScaling
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeActualMarkedTaggedKVCorrectedLimitBracketFull (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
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
      (r rB:ℕ→ℕ) (u:ASEPFiniteRangeArrowL2 D)
      (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0),
      let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p.rate p.nonneg
      let M:=asepFiniteRangeMarkedCompletedEnvMartingale D ρ p.rate V g r
      let X:=fun t a=>asepFiniteRangeMarkedAxisRawMartingale D p.rate k t a+M t a
      let B:=asepFiniteRangeMarkedCompletedCorrectedBracket D ρ p.rate k V g rB
      StrictMono r∧StrictMono rB∧
      Tendsto (fun n=>actualPalmMarkedKVMass n*‖actualPalmCylinderLp (V n) (g n) (hg n)‖^2) atTop (𝓝 0)∧
      (∀n,‖((actualPalmMarkedKVMass n:ℝ):ℂ) • actualPalmCylinderLp (V n) (g n) (hg n)-
       asepFiniteRangeCylinderGeneratorLp ρ D p.rate (V n) (g n) (hg n)-asepFiniteRangeDriftCloud ρ D p.rate k‖≤
        (1+actualPalmMarkedKVMass n)*(actualPalmMarkedKVMass n)^2)∧
      Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p.rate p.nonneg p.positive
        (asepFiniteRangeMarkedCylinderGraphVector D ρ p.rate (V n) (g n) (hg n))) atTop (𝓝 u)∧
      (∀t,MemLp (X t) 2 μ)∧asepFiniteRangeMarkedNaturalMartingaleProperty D μ X∧
      asepFiniteRangeMarkedNaturalMartingaleProperty D μ (fun t a=>(X t a)^2-B t a)∧
      (∀ᵐa∂μ,B 0 a=0∧Continuous (fun t=>B t a)∧Monotone (fun t=>B t a))∧
      Tendsto (fun T:ℝ=>∫a,|T⁻¹*B T.toNNReal a-‖asepFiniteRangeRawTagArrowField ρ D p.rate k+u‖^2| ∂μ) atTop (𝓝 0)∧
      (∀S:NNReal,∀ε:ℝ,0<ε→Tendsto (fun T:ℝ=>μ {a|∃s:NNReal,s≤S∧ε < |T⁻¹*B (T*(s:ℝ)).toNNReal a-‖asepFiniteRangeRawTagArrowField ρ D p.rate k+u‖^2*(s:ℝ)|}) atTop (𝓝 0))∧
      (∀t,∃hG:MemLp (M t) 2 μ,
        Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p.rate p.nonneg p.positive (V n) (g n) t) atTop (𝓝 (hG.toLp _)))∧
      (∀ᵐa∂μ,∀T:NNReal,∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀t≤T,|asepFiniteRangeMarkedEnvMartingale D ρ p.rate (V (r n)) (g (r n)) t a-M t a|≤ε)∧
      (∀t,∃hB:MemLp (B t) 1 μ,Tendsto (fun n=>asepFiniteRangeMarkedCorrectedCylinderBracketL1Vector D hD ρ hρ hρ1 p.rate p.nonneg p.positive k (V n) (g n) (hg n) (hR n) t) atTop (𝓝 (hB.toLp _))):=by
  obtain ⟨u,V,g,hg,hR,hMass,hDef,hGrad,_⟩:=asepFiniteRangeActualMarkedTaggedKVTerminalL2 ρ hρ hρ1 D hD hU hSym p M hM K C hK hC hform hsector hv k
  obtain ⟨r,rB,hr,hrB,hM,hMart,hBmart,hBpath,hL,hMp,hBL⟩:=
    asepFiniteRangeMarkedCompletedCorrectedBracketMartingale D hD ρ hρ hρ1 p.rate p.nonneg p.positive k V g hg hR u hGrad
  have hScale:=asepFiniteRangeMarkedCompletedBracketScalingL1 D hD ρ hρ hρ1 p.rate p.nonneg p.positive k V g hg hR u hGrad _ hBL
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p.rate p.nonneg
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p.rate p.nonneg
  have hI (t:NNReal):Integrable (asepFiniteRangeMarkedCompletedCorrectedBracket D ρ p.rate k V g rB t) μ:=by
    obtain ⟨h,_⟩:=hBL t
    exact h.integrable (by norm_num)
  have hPath:∀ᵐa∂μ,asepFiniteRangeMarkedCompletedCorrectedBracket D ρ p.rate k V g rB 0 a=0∧Monotone (fun t=>asepFiniteRangeMarkedCompletedCorrectedBracket D ρ p.rate k V g rB t a):=hBpath.mono fun a ha=>⟨ha.1,ha.2.2⟩
  have hUni:=actualPalmBracketUniformScalingInProbability μ _ _ (sq_nonneg ‖asepFiniteRangeRawTagArrowField ρ D p.rate k+u‖) hPath hI hScale
  exact ⟨V,g,hg,r,rB,u,hR,hr,hrB,hMass,hDef,hGrad,hM,hMart,hBmart,hBpath,hScale,hUni,hL,hMp,hBL⟩
#print axioms asepFiniteRangeActualMarkedTaggedKVCorrectedLimitBracketFull
end
end ASEPTwoPin
