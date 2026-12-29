import ASEPActualPalmMarkedCorrectedBracketPathSubsequence
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

def actualPalmMarkedCompletedCorrectedBracket (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r:ℕ→ℕ) (t:NNReal):ActualPalmMarkedRealTimePath→ℝ:=
  actualPalmPointwiseRealLimit (fun n=>actualPalmMarkedCorrectedCylinderBracket ρ p k (V (r n)) (g (r n)) t)

theorem actualPalmMarkedCompletedCorrectedBracketAdapted (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r:ℕ→ℕ) (t:NNReal):
    @StronglyMeasurable ActualPalmMarkedRealTimePath ℝ _ (actualPalmMarkedNaturalPast t) (actualPalmMarkedCompletedCorrectedBracket ρ p k V g r t):=by
  letI:MeasurableSpace ActualPalmMarkedRealTimePath:=actualPalmMarkedNaturalPast t
  exact (actualPalmPointwiseRealLimitMeasurable _ (fun n=>(actualPalmMarkedCorrectedCylinderBracketAdapted ρ p k (V (r n)) (g (r n)) t).measurable)).stronglyMeasurable

theorem actualPalmMarkedCompletedCorrectedBracketPath (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (u:ActualPalmArrowL2)
    (hU:Tendsto (fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n))) atTop (𝓝 u)):
    ∃r:ℕ→ℕ,StrictMono r∧
      let B:=actualPalmMarkedCompletedCorrectedBracket ρ p k V g r
      (∀t,@StronglyMeasurable ActualPalmMarkedRealTimePath ℝ _ (actualPalmMarkedNaturalPast t) (B t))∧
      ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      B 0 a=0∧Continuous (fun t=>B t a)∧Monotone (fun t=>B t a)∧
      (∀t,Tendsto (fun n=>actualPalmMarkedCorrectedCylinderBracket ρ p k (V (r n)) (g (r n)) t a) atTop (𝓝 (B t a)))∧
      ∀T:NNReal,∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀t≤T,|actualPalmMarkedCorrectedCylinderBracket ρ p k (V (r n)) (g (r n)) t a-B t a|≤ε:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  obtain ⟨r,hr,hA⟩:=actualPalmMarkedCorrectedBracketPathSubsequence ρ hρ hρ1 p hp hpos k V g hg hR u hU
  refine ⟨r,hr,actualPalmMarkedCompletedCorrectedBracketAdapted ρ p k V g r,?_⟩
  have hP:∀ᵐa∂μ,∀n:ℕ,actualPalmMarkedCorrectedCylinderBracket ρ p k (V (r n)) (g (r n)) 0 a=0∧
      Continuous (fun t=>actualPalmMarkedCorrectedCylinderBracket ρ p k (V (r n)) (g (r n)) t a)∧
      Monotone (fun t=>actualPalmMarkedCorrectedCylinderBracket ρ p k (V (r n)) (g (r n)) t a):=by
    rw [ae_all_iff];exact fun n=>actualPalmMarkedCorrectedBracketContinuousMonotone ρ hρ hρ1 p hp hpos k (V (r n)) (g (r n)) (hg _) (hR _)
  filter_upwards [hA,hP] with a ha hp'
  let F:=fun n t=>actualPalmMarkedCorrectedCylinderBracket ρ p k (V (r n)) (g (r n)) t a
  let B:=fun t=>actualPalmMarkedCompletedCorrectedBracket ρ p k V g r t a
  obtain ⟨hC,hUniform⟩:=actualPalmGeometricPathLimitUniform F ha
  have hL:∀t,Tendsto (fun n=>F n t) atTop (𝓝 (B t)):=fun t=>actualPalmPointwiseRealLimitTendsto _ t (hC t)
  have hzero:B 0=0:=by
    apply tendsto_nhds_unique (hL 0)
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n=>(hp' n).1.symm)
  have hmono:Monotone B:=by
    intro s t hst
    exact le_of_tendsto_of_tendsto (hL s) (hL t) (Eventually.of_forall fun n=>(hp' n).2.2 hst)
  have hCont:Continuous B:=by
    rw [continuous_iff_continuousAt]
    intro t
    have hU':TendstoUniformlyOn F B atTop (Set.Iic (t+1)):=by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N,HN⟩:=hUniform (t+1) (ε/2) (by positivity)
      filter_upwards [eventually_ge_atTop N] with n hn x hx
      rw [Real.dist_eq,abs_sub_comm]
      exact (HN n hn x hx).trans_lt (by linarith)
    exact (hU'.continuousOn (Eventually.of_forall fun n=>(hp' n).2.1.continuousOn)).continuousAt (Iic_mem_nhds (by simp))
  exact ⟨hzero,hCont,hmono,hL,hUniform⟩
#print axioms actualPalmMarkedCompletedCorrectedBracketAdapted
#print axioms actualPalmMarkedCompletedCorrectedBracketPath
end
end ASEPTwoPin
