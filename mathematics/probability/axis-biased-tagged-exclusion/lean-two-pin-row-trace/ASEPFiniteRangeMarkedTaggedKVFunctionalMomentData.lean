import ASEPFiniteRangeMarkedAllHorizonPhysicalL2Error
import ASEPFiniteRangeMarkedCorrectedCadlagZero
import ASEPFiniteRangeMarkedTaggedKVMartingaleBracketLindeberg
import ASEPFiniteRangeMarkedTaggedKVFunctionalDisplacementComparison
import ASEPActualPalmTaggedProxyAllHorizonTransfer
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 8000000

theorem asepFiniteRangeActualMarkedTaggedKVFunctionalMomentData (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (hU:asepFiniteRangeUnitSupport⊆D)
    (hSym:∀z,-z∈D↔z∈D) (p:ASEPFiniteRangePositiveRate D)
    (W:ℝ) (hW:∀k,|asepFiniteRangeRateMean D p.rate k|/2<W) (K C:ℝ) (hK:1≤K) (hC:0≤C)
    (hform:let c:=asepFiniteRangeMatchedRateData D hU p.rate W hW
      ∀f,asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD c f∧
      asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD c f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f)
    (hsector:let c:=asepFiniteRangeMatchedRateData D hU p.rate W hW
      let d:=asepFiniteRangeMatchedDifference D hU p.rate W hW
      let r:=asepFiniteRangeCushionRateData D hU d
      let t:=asepFiniteRangeCushionedRateData D hU d (asepFiniteRangeMatchedDifferenceOutsideNonneg D hU p.rate p.nonneg W hW)
      ∀u v:asepFiniteRangeCommonCylinderCore,
      ‖inner ℂ ((asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD t-asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD r) u) v.1‖≤
        C*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD c u‖*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD c v‖)
    (hv:∃i,asepFiniteRangeRateMean D p.rate i≠0) (k:Fin 2):
    ∃(V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0) (r rB:ℕ→ℕ) (u:(ASEPFiniteRangeArrowL2 D)),
      let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p.rate p.nonneg
      let M:=asepFiniteRangeMarkedCompletedEnvMartingale D ρ p.rate V g r
      let X:=fun t a=>asepFiniteRangeMarkedAxisRawMartingale D p.rate k t a+M t a
      let B:=asepFiniteRangeMarkedCompletedCorrectedBracket D ρ p.rate k V g rB
      let c:=‖asepFiniteRangeRawTagArrowField ρ D p.rate k+u‖^2
      (∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)∧
      Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p.rate p.nonneg p.positive (asepFiniteRangeMarkedCylinderGraphVector D ρ p.rate (V n) (g n) (hg n))) atTop (𝓝 u)∧
      (∀t,∃hG:MemLp (M t) 2 μ,Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p.rate p.nonneg p.positive (V n) (g n) t) atTop (𝓝 (hG.toLp _)))∧
      asepFiniteRangeMarkedNaturalMartingaleProperty D μ M∧
      (∀t,@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast D t) (B t))∧
      StrictMono r∧StrictMono rB∧
      (∀t,MemLp (X t) 2 μ)∧asepFiniteRangeMarkedNaturalMartingaleProperty D μ X∧
      asepFiniteRangeMarkedNaturalMartingaleProperty D μ (fun t a=>(X t a)^2-B t a)∧
      (∀ᵐa∂μ,B 0 a=0∧Continuous (fun t=>B t a)∧Monotone (fun t=>B t a))∧
      (∀S:NNReal,∀ε:ℝ,0<ε→Tendsto (fun T:ℝ=>μ {a|∃s:NNReal,s≤S∧ε < |T⁻¹*B (T*(s:ℝ)).toNNReal a-c*(s:ℝ)| }) atTop (𝓝 0))∧
      (∀ε η:ℝ,0<ε→0<η→∃T₀:NNReal,0<T₀∧∀T≥T₀,
        ∃H:(ASEPFiniteRangeMarkedRealTimePath D)→ℝ≥0∞,Measurable H∧
          (∀ᵐa∂μ,ENNReal.ofReal ((T:ℝ)⁻¹)*actualPalmLargeJumpSquareSum (fun t=>X t a) T (ε*Real.sqrt T)≤H a)∧
          (∫⁻a,H a ∂μ)≤ENNReal.ofReal η)∧
      (∀ᵐa∂μ,X 0 a=0∧
        (∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>X v.toNNReal a) (𝓝[≥] t) (𝓝 (X t.toNNReal a)))∧
        (∀t:ℝ,0<t→∃L:ℝ,Tendsto (fun v:ℝ=>X v.toNNReal a) (𝓝[<] t) (𝓝 L)))∧
      Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,(asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate k T a-X T a)^2 ∂μ)) atTop (𝓝 0)∧
      (∀ε:ℝ,0<ε→Tendsto (fun T:NNReal=>μ {a|∃t:NNReal,t≤T∧ε*Real.sqrt (T:ℝ) < 
        |asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate k t a-X t a| }) atTop (𝓝 0)):=by
  obtain ⟨u,V,g,hg,hR,hMass,hDef,hGrad,_⟩:=asepFiniteRangeActualMarkedTaggedKVTerminalL2 ρ hρ hρ1 D hD hU hSym p W hW K C hK hC hform hsector hv k
  obtain ⟨r,rB,hr,hrB,hM,hMart,hBmart,hBpath,hL,hMpath,hBL⟩:=asepFiniteRangeMarkedCompletedCorrectedBracketMartingale D hD ρ hρ hρ1 p.rate p.nonneg p.positive k V g hg hR u hGrad
  let M:=asepFiniteRangeMarkedCompletedEnvMartingale D ρ p.rate V g r
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p.rate p.nonneg
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p.rate p.nonneg
  let B:=asepFiniteRangeMarkedCompletedCorrectedBracket D ρ p.rate k V g rB
  let c:=‖asepFiniteRangeRawTagArrowField ρ D p.rate k+u‖^2
  have hEnv:asepFiniteRangeMarkedNaturalMartingaleProperty D μ M:=by
    refine ⟨asepFiniteRangeMarkedCompletedEnvMartingaleAdapted D ρ p.rate V g r,fun t=>(hL t).choose.integrable (by norm_num),?_⟩
    intro s t hst S hS
    have hS':MeasurableSet S:=asepFiniteRangeMarkedNaturalPastLE D s S hS
    have Hs:=actualPalmL2SetIntegralLimit μ S hS' (fun n=>asepFiniteRangeMarkedEnvMartingale D ρ p.rate (V n) (g n) s)
      (fun n=>asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p.rate p.nonneg p.positive (V n) (g n) s) (M s) (hL s).choose (hL s).choose_spec
    have Ht:=actualPalmL2SetIntegralLimit μ S hS' (fun n=>asepFiniteRangeMarkedEnvMartingale D ρ p.rate (V n) (g n) t)
      (fun n=>asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p.rate p.nonneg p.positive (V n) (g n) t) (M t) (hL t).choose (hL t).choose_spec
    apply tendsto_nhds_unique Ht
    apply Hs.congr'
    filter_upwards [] with n
    exact ((asepFiniteRangeMarkedEnvCylinderMartingale D ρ hρ hρ1 p.rate p.nonneg p.positive (V n) (g n) (hg n)).2.2 s t hst S hS).symm
  have hCad:=asepFiniteRangeMarkedCompletedEnvCadlagAE D ρ hρ hρ1 p.rate p.nonneg p.positive V g r hMpath
  have hI(t:NNReal):Integrable (B t) μ:=memLp_one_iff_integrable.mp (hBL t).choose
  have hScale:=asepFiniteRangeMarkedCompletedBracketScalingL1 D hD ρ hρ hρ1 p.rate p.nonneg p.positive k V g hg hR u hGrad B hBL
  refine ⟨V,g,hg,r,rB,u,hR,hGrad,hL,hEnv,asepFiniteRangeMarkedCompletedCorrectedBracketAdapted D ρ p.rate k V g rB,hr,hrB,hM,hMart,hBmart,hBpath,
    actualPalmBracketUniformScalingInProbability μ B c (sq_nonneg _) (hBpath.mono fun a ha=>⟨ha.1,ha.2.2⟩) hI hScale,
    asepFiniteRangeMarkedCorrectedJumpLindeberg D hD ρ hρ hρ1 p.rate p.nonneg p.positive k V g hg hR u hGrad M hEnv hL (hCad.mono fun a ha=>ha.1) (hCad.mono fun a ha=>ha.2),
    asepFiniteRangeMarkedCorrectedCadlagZeroAE D ρ hρ hρ1 p.rate p.nonneg p.positive k V g r hMpath,
    asepFiniteRangeMarkedAllHorizonPhysicalL2Error D hD ρ hρ hρ1 p.rate p.nonneg p.positive k V g hg u M hR hMass hDef hGrad hL,?_⟩
  let Y:=fun t a=>asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate k t a-(asepFiniteRangeMarkedAxisRawMartingale D p.rate k t a+M t a)
  apply actualPalmTaggedProxyAllHorizonTransfer μ Y
  have hXT:=asepFiniteRangeActualMatchedDriftScaledTight ρ hρ hρ1 D hD hU hSym p W hW K C hK hC hform hsector hv k
  have H:=asepFiniteRangeMarkedTaggedKVFunctionalDisplacementComparison D hD ρ hρ hρ1 p.rate p.nonneg p.positive k hXT V g hg u M hR hMass hDef hGrad hL hEnv (hCad.mono fun a ha=>ha.1)
  intro ε hε
  unfold Y
  simp_rw [←sub_sub]
  exact H ε hε

#print axioms asepFiniteRangeActualMarkedTaggedKVFunctionalMomentData
end
end ASEPTwoPin
