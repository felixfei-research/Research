import ASEPFiniteRangeMarkedWeightedCorrectedBracketPathSubsequence
import ASEPActualPalmMarkedCompletedCorrectedBracketPath
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem asepFiniteRangeMarkedWeightedCorrectedCylinderBracketAdapted (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal):
    @StronglyMeasurable _ _ _ ((asepFiniteRangeMarkedNaturalPast D) t) (asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g t):=by
  letI:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath D):=(asepFiniteRangeMarkedNaturalPast D) t
  let w:=asepFiniteRangeMarkedWeightedJumpWeight D k
  have hR (i j:{z:Site // z∈D}):StronglyMeasurable (fun a=>w i*w j*asepFiniteRangeMarkedRawCountBracket D p i j t a):=
    stronglyMeasurable_const.mul (asepFiniteRangeMarkedRawCountBracketAdapted D p i j t)
  have hM (i:{z:Site // z∈D}):StronglyMeasurable (fun a=>2*w i*asepFiniteRangeMarkedMixedBracket D ρ p i V g t a):=
    stronglyMeasurable_const.mul (asepFiniteRangeMarkedAdaptedSupIntegralMeasurable D _ t)
  have hS (S:Finset ({z:Site // z∈D})) (f:{z:Site // z∈D}→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ) (hf:∀i,StronglyMeasurable (f i)):
      StronglyMeasurable (fun a=>∑i∈S,f i a):=by
    induction S using Finset.induction_on with
    | empty=>simpa using (stronglyMeasurable_const:StronglyMeasurable (fun _:(ASEPFiniteRangeMarkedRealTimePath D)=>(0:ℝ)))
    | insert i S hi ih=>simp_rw [Finset.sum_insert hi];exact (hf i).add ih
  exact ((hS univ (fun i a=>∑j:{z:Site // z∈D},w i*w j*asepFiniteRangeMarkedRawCountBracket D p i j t a)
    (fun i=>hS univ _ (hR i))).add (hS (Finset.univ:Finset ({z:Site // z∈D})) (fun i a=>2*w i*asepFiniteRangeMarkedMixedBracket D ρ p i V g t a) hM)).add (asepFiniteRangeMarkedCylinderBracketAdapted D ρ p V g t)

def asepFiniteRangeMarkedWeightedCompletedCorrectedBracket (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (k:{z:Site // z∈D}→ℝ)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r:ℕ→ℕ) (t:NNReal):(ASEPFiniteRangeMarkedRealTimePath D)→ℝ:=
  actualPalmPointwiseRealLimit (fun n=>asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k (V (r n)) (g (r n)) t)

theorem asepFiniteRangeMarkedWeightedCompletedCorrectedBracketAdapted (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (k:{z:Site // z∈D}→ℝ)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r:ℕ→ℕ) (t:NNReal):
    @StronglyMeasurable (ASEPFiniteRangeMarkedRealTimePath D) ℝ _ ((asepFiniteRangeMarkedNaturalPast D) t) (asepFiniteRangeMarkedWeightedCompletedCorrectedBracket D ρ p k V g r t):=by
  letI:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath D):=(asepFiniteRangeMarkedNaturalPast D) t
  exact (actualPalmPointwiseRealLimitMeasurable _ (fun n=>(asepFiniteRangeMarkedWeightedCorrectedCylinderBracketAdapted D ρ p k (V (r n)) (g (r n)) t).measurable)).stronglyMeasurable

theorem asepFiniteRangeMarkedWeightedCompletedCorrectedBracketPath (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (u:(ASEPFiniteRangeArrowL2 D))
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))) atTop (𝓝 u)):
    ∃r:ℕ→ℕ,StrictMono r∧
      let B:=asepFiniteRangeMarkedWeightedCompletedCorrectedBracket D ρ p k V g r
      (∀t,@StronglyMeasurable (ASEPFiniteRangeMarkedRealTimePath D) ℝ _ ((asepFiniteRangeMarkedNaturalPast D) t) (B t))∧
      ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      B 0 a=0∧Continuous (fun t=>B t a)∧Monotone (fun t=>B t a)∧
      (∀t,Tendsto (fun n=>asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k (V (r n)) (g (r n)) t a) atTop (𝓝 (B t a)))∧
      ∀T:NNReal,∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀t≤T,|asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k (V (r n)) (g (r n)) t a-B t a|≤ε:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  obtain ⟨r,hr,hA⟩:=asepFiniteRangeMarkedWeightedCorrectedBracketPathSubsequence D hD ρ hρ hρ1 p hp hpos k V g hg hR u hU
  refine ⟨r,hr,asepFiniteRangeMarkedWeightedCompletedCorrectedBracketAdapted D ρ p k V g r,?_⟩
  have hP:∀ᵐa∂μ,∀n:ℕ,asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k (V (r n)) (g (r n)) 0 a=0∧
      Continuous (fun t=>asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k (V (r n)) (g (r n)) t a)∧
      Monotone (fun t=>asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k (V (r n)) (g (r n)) t a):=by
    rw [ae_all_iff];exact fun n=>asepFiniteRangeMarkedWeightedCorrectedBracketContinuousMonotone D ρ hρ hρ1 p hp hpos k (V (r n)) (g (r n)) (hg _) (hR _)
  filter_upwards [hA,hP] with a ha hp'
  let F:=fun n t=>asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k (V (r n)) (g (r n)) t a
  let B:=fun t=>asepFiniteRangeMarkedWeightedCompletedCorrectedBracket D ρ p k V g r t a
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
#print axioms asepFiniteRangeMarkedWeightedCorrectedCylinderBracketAdapted
#print axioms asepFiniteRangeMarkedWeightedCompletedCorrectedBracketAdapted
#print axioms asepFiniteRangeMarkedWeightedCompletedCorrectedBracketPath
end
end ASEPTwoPin
