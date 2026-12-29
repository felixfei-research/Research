import ASEPActualPalmMarkedBracketUniformScaling
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem actualPalmMarkedTaggedKVUniformBracketScaling (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    ∃(V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r rB:ℕ→ℕ) (u:ActualPalmArrowL2),
      let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
      let M:=actualPalmMarkedCompletedEnvMartingale ρ p V g r
      let X:=fun t a=>actualPalmMarkedAxisRawMartingale p k t a+M t a
      let B:=actualPalmMarkedCompletedCorrectedBracket ρ p k V g rB
      let c:=‖actualPalmRawTagArrowField ρ p k+u‖^2
      StrictMono r∧StrictMono rB∧
      (∀t,MemLp (X t) 2 μ)∧actualPalmMarkedNaturalMartingaleProperty μ X∧
      actualPalmMarkedNaturalMartingaleProperty μ (fun t a=>(X t a)^2-B t a)∧
      (∀ᵐa∂μ,B 0 a=0∧Continuous (fun t=>B t a)∧Monotone (fun t=>B t a))∧
      Tendsto (fun T:ℝ=>∫a,|T⁻¹*B T.toNNReal a-c| ∂μ) atTop (𝓝 0)∧
      (∀S:NNReal,∀ε:ℝ,0<ε→Tendsto (fun T:ℝ=>μ {a|∃s:NNReal,s≤S∧ε < |T⁻¹*B (T*(s:ℝ)).toNNReal a-c*(s:ℝ)| }) atTop (𝓝 0))∧
      Tendsto (fun n=>actualPalmMarkedKVMass n*(∫a,(actualPalmMarkedCenteredAxisDisplacement ρ p k (actualPalmMarkedKVTime n) a-
        actualPalmMarkedAxisRawMartingale p k (actualPalmMarkedKVTime n) a-M (actualPalmMarkedKVTime n) a)^2 ∂μ)) atTop (𝓝 0):=by
  obtain ⟨V,g,r,rB,u,hr,hrB,hM,hMart,hBmart,hBpath,hScale,hTerminal⟩:=actualPalmMarkedTaggedKVCorrectedLimitBracketFull ρ hρ hρ1 p hp hpos hx hy k hv
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let M:=actualPalmMarkedCompletedEnvMartingale ρ p V g r
  let X:=fun t a=>actualPalmMarkedAxisRawMartingale p k t a+M t a
  let B:=actualPalmMarkedCompletedCorrectedBracket ρ p k V g rB
  let c:=‖actualPalmRawTagArrowField ρ p k+u‖^2
  have hI:∀t,Integrable (B t) μ:=by
    intro t
    have h:=((memLp_two_iff_integrable_sq (hM t).aestronglyMeasurable).mp (hM t)).sub (hBmart.2.1 t)
    convert h using 1
    funext a
    change B t a=X t a^2-(X t a^2-B t a)
    ring
  refine ⟨V,g,r,rB,u,hr,hrB,hM,hMart,hBmart,hBpath,hScale,?_,hTerminal⟩
  exact actualPalmBracketUniformScalingInProbability μ B c (sq_nonneg _) (hBpath.mono fun a ha=>⟨ha.1,ha.2.2⟩) hI hScale

#print axioms actualPalmMarkedTaggedKVUniformBracketScaling
end
end ASEPTwoPin
