import ASEPActualPalmMarkedAllHorizonPhysicalL2Error
import ASEPActualPalmTaggedProxyAllHorizonTransfer
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 8000000

theorem actualPalmMarkedTaggedKVFunctionalMomentData (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    ∃(V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0) (r rB:ℕ→ℕ) (u:ActualPalmArrowL2),
      let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
      let M:=actualPalmMarkedCompletedEnvMartingale ρ p V g r
      let X:=fun t a=>actualPalmMarkedAxisRawMartingale p k t a+M t a
      let B:=actualPalmMarkedCompletedCorrectedBracket ρ p k V g rB
      let c:=‖actualPalmRawTagArrowField ρ p k+u‖^2
      (∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)∧
      Tendsto (fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n))) atTop (𝓝 u)∧
      (∀t,∃hG:MemLp (M t) 2 μ,Tendsto (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V n) (g n) t) atTop (𝓝 (hG.toLp _)))∧
      actualPalmMarkedNaturalMartingaleProperty μ M∧
      (∀t,@StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast t) (B t))∧
      StrictMono r∧StrictMono rB∧
      (∀t,MemLp (X t) 2 μ)∧actualPalmMarkedNaturalMartingaleProperty μ X∧
      actualPalmMarkedNaturalMartingaleProperty μ (fun t a=>(X t a)^2-B t a)∧
      (∀ᵐa∂μ,B 0 a=0∧Continuous (fun t=>B t a)∧Monotone (fun t=>B t a))∧
      (∀S:NNReal,∀ε:ℝ,0<ε→Tendsto (fun T:ℝ=>μ {a|∃s:NNReal,s≤S∧ε < |T⁻¹*B (T*(s:ℝ)).toNNReal a-c*(s:ℝ)| }) atTop (𝓝 0))∧
      (∀ε η:ℝ,0<ε→0<η→∃T₀:NNReal,0<T₀∧∀T≥T₀,
        ∃H:ActualPalmMarkedRealTimePath→ℝ≥0∞,Measurable H∧
          (∀ᵐa∂μ,ENNReal.ofReal ((T:ℝ)⁻¹)*actualPalmLargeJumpSquareSum (fun t=>X t a) T (ε*Real.sqrt T)≤H a)∧
          (∫⁻a,H a ∂μ)≤ENNReal.ofReal η)∧
      (∀ᵐa∂μ,X 0 a=0∧
        (∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>X v.toNNReal a) (𝓝[≥] t) (𝓝 (X t.toNNReal a)))∧
        (∀t:ℝ,0<t→∃L:ℝ,Tendsto (fun v:ℝ=>X v.toNNReal a) (𝓝[<] t) (𝓝 L)))∧
      Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,(actualPalmMarkedCenteredAxisDisplacement ρ p k T a-X T a)^2 ∂μ)) atTop (𝓝 0)∧
      (∀ε:ℝ,0<ε→Tendsto (fun T:NNReal=>μ {a|∃t:NNReal,t≤T∧ε*Real.sqrt (T:ℝ) <
        |actualPalmMarkedCenteredAxisDisplacement ρ p k t a-X t a|}) atTop (𝓝 0)):=by
  obtain ⟨V,g,hg,u,hR,hMass,hDef,hU,_⟩:=actualPalmMarkedTaggedKVTerminalL2Limit ρ hρ hρ1 p hp hpos hx hy k hv
  obtain ⟨r,rB,hr,hrB,hM,hMart,hBmart,hBpath,hL,hMpath,hBL⟩:=actualPalmMarkedCompletedCorrectedBracketMartingale ρ hρ hρ1 p hp hpos k V g hg hR u hU
  let M:=actualPalmMarkedCompletedEnvMartingale ρ p V g r
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let B:=actualPalmMarkedCompletedCorrectedBracket ρ p k V g rB
  let c:=‖actualPalmRawTagArrowField ρ p k+u‖^2
  have hEnv:actualPalmMarkedNaturalMartingaleProperty μ M:=by
    refine ⟨actualPalmMarkedCompletedEnvMartingaleAdapted ρ p V g r,fun t=>(hL t).choose.integrable (by norm_num),?_⟩
    intro s t hst S hS
    have hS':MeasurableSet S:=actualPalmMarkedNaturalPastLE s S hS
    have Hs:=actualPalmL2SetIntegralLimit μ S hS' (fun n=>actualPalmMarkedEnvMartingale ρ p (V n) (g n) s)
      (fun n=>actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos (V n) (g n) s) (M s) (hL s).choose (hL s).choose_spec
    have Ht:=actualPalmL2SetIntegralLimit μ S hS' (fun n=>actualPalmMarkedEnvMartingale ρ p (V n) (g n) t)
      (fun n=>actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos (V n) (g n) t) (M t) (hL t).choose (hL t).choose_spec
    apply tendsto_nhds_unique Ht
    apply Hs.congr'
    filter_upwards [] with n
    exact ((actualPalmMarkedEnvCylinderMartingale ρ hρ hρ1 p hp hpos (V n) (g n) (hg n)).2.2 s t hst S hS).symm
  have hCad:=actualPalmMarkedCompletedEnvCadlagAE ρ hρ hρ1 p hp hpos V g r hMpath
  have hI(t:NNReal):Integrable (B t) μ:=memLp_one_iff_integrable.mp (hBL t).choose
  have hScale:=actualPalmMarkedCompletedBracketScalingL1 ρ hρ hρ1 p hp hpos k V g hg hR u hU B hBL
  refine ⟨V,g,hg,r,rB,u,hR,hU,hL,hEnv,actualPalmMarkedCompletedCorrectedBracketAdapted ρ p k V g rB,hr,hrB,hM,hMart,hBmart,hBpath,
    actualPalmBracketUniformScalingInProbability μ B c (sq_nonneg _) (hBpath.mono fun a ha=>⟨ha.1,ha.2.2⟩) hI hScale,
    actualPalmMarkedCorrectedJumpLindeberg ρ hρ hρ1 p hp hpos k V g hg hR u hU M hEnv hL (hCad.mono fun a ha=>ha.1) (hCad.mono fun a ha=>ha.2),actualPalmMarkedCorrectedCadlagZeroAE ρ hρ hρ1 p hp hpos k V g r hMpath,
    actualPalmMarkedAllHorizonPhysicalL2Error ρ hρ hρ1 p hp hpos k V g hg u M hR hMass hDef hU hL,?_⟩
  let Y:=fun t a=>actualPalmMarkedCenteredAxisDisplacement ρ p k t a-(actualPalmMarkedAxisRawMartingale p k t a+M t a)
  apply actualPalmTaggedProxyAllHorizonTransfer μ Y
  have H:=actualPalmMarkedTaggedKVFunctionalDisplacementComparison ρ hρ hρ1 p hp hpos hx hy k hv V g hg u M hR hMass hDef hU hL hEnv (hCad.mono fun a ha=>ha.1)
  intro ε hε
  unfold Y
  simp_rw [←sub_sub]
  exact H ε hε

#print axioms actualPalmMarkedTaggedKVFunctionalMomentData
end
end ASEPTwoPin
