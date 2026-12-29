import ASEPFiniteRangeMarkedCorrectedBracketPathSubsequence
import ASEPActualPalmMarkedCompletedCorrectedBracketPath
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

def asepFiniteRangeMarkedCompletedCorrectedBracket (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (k:Fin 2)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r:ℕ→ℕ) (t:NNReal):(ASEPFiniteRangeMarkedRealTimePath D)→ℝ:=
  actualPalmPointwiseRealLimit (fun n=>asepFiniteRangeMarkedCorrectedCylinderBracket D ρ p k (V (r n)) (g (r n)) t)

theorem asepFiniteRangeMarkedCompletedCorrectedBracketAdapted (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (k:Fin 2)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r:ℕ→ℕ) (t:NNReal):
    @StronglyMeasurable (ASEPFiniteRangeMarkedRealTimePath D) ℝ _ ((asepFiniteRangeMarkedNaturalPast D) t) (asepFiniteRangeMarkedCompletedCorrectedBracket D ρ p k V g r t):=by
  letI:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath D):=(asepFiniteRangeMarkedNaturalPast D) t
  exact (actualPalmPointwiseRealLimitMeasurable _ (fun n=>(asepFiniteRangeMarkedCorrectedCylinderBracketAdapted D ρ p k (V (r n)) (g (r n)) t).measurable)).stronglyMeasurable

theorem asepFiniteRangeMarkedCompletedCorrectedBracketPath (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:Fin 2)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (u:(ASEPFiniteRangeArrowL2 D))
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))) atTop (𝓝 u)):
    ∃r:ℕ→ℕ,StrictMono r∧
      let B:=asepFiniteRangeMarkedCompletedCorrectedBracket D ρ p k V g r
      (∀t,@StronglyMeasurable (ASEPFiniteRangeMarkedRealTimePath D) ℝ _ ((asepFiniteRangeMarkedNaturalPast D) t) (B t))∧
      ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      B 0 a=0∧Continuous (fun t=>B t a)∧Monotone (fun t=>B t a)∧
      (∀t,Tendsto (fun n=>asepFiniteRangeMarkedCorrectedCylinderBracket D ρ p k (V (r n)) (g (r n)) t a) atTop (𝓝 (B t a)))∧
      ∀T:NNReal,∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀t≤T,|asepFiniteRangeMarkedCorrectedCylinderBracket D ρ p k (V (r n)) (g (r n)) t a-B t a|≤ε:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  obtain ⟨r,hr,hA⟩:=asepFiniteRangeMarkedCorrectedBracketPathSubsequence D hD ρ hρ hρ1 p hp hpos k V g hg hR u hU
  refine ⟨r,hr,asepFiniteRangeMarkedCompletedCorrectedBracketAdapted D ρ p k V g r,?_⟩
  have hP:∀ᵐa∂μ,∀n:ℕ,asepFiniteRangeMarkedCorrectedCylinderBracket D ρ p k (V (r n)) (g (r n)) 0 a=0∧
      Continuous (fun t=>asepFiniteRangeMarkedCorrectedCylinderBracket D ρ p k (V (r n)) (g (r n)) t a)∧
      Monotone (fun t=>asepFiniteRangeMarkedCorrectedCylinderBracket D ρ p k (V (r n)) (g (r n)) t a):=by
    rw [ae_all_iff];exact fun n=>asepFiniteRangeMarkedCorrectedBracketContinuousMonotone D ρ hρ hρ1 p hp hpos k (V (r n)) (g (r n)) (hg _) (hR _)
  filter_upwards [hA,hP] with a ha hp'
  let F:=fun n t=>asepFiniteRangeMarkedCorrectedCylinderBracket D ρ p k (V (r n)) (g (r n)) t a
  let B:=fun t=>asepFiniteRangeMarkedCompletedCorrectedBracket D ρ p k V g r t a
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
#print axioms asepFiniteRangeMarkedCompletedCorrectedBracketAdapted
#print axioms asepFiniteRangeMarkedCompletedCorrectedBracketPath
end
end ASEPTwoPin
