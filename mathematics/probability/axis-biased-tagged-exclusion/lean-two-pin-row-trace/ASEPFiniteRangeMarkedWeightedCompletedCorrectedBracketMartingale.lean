import ASEPFiniteRangeMarkedWeightedCompletedBracketL1
import ASEPActualPalmMarkedCompletedCorrectedBracketMartingale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 7000000

def asepFiniteRangeMarkedWeightedRawMartingaleL2Vector (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ) (T:NNReal):
    Lp ℝ 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=
  (asepFiniteRangeMarkedWeightedRawMartingaleL2 D ρ hρ hρ1 p hp hpos k T).toLp _

theorem asepFiniteRangeMarkedWeightedCompletedCorrectedBracketMartingale (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (u:(ASEPFiniteRangeArrowL2 D))
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))) atTop (𝓝 u)):
    ∃r rB:ℕ→ℕ,StrictMono r∧StrictMono rB∧
      let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
      let M:=fun t a=>asepFiniteRangeMarkedWeightedRawMartingale D p k t a+asepFiniteRangeMarkedCompletedEnvMartingale D ρ p V g r t a
      let B:=asepFiniteRangeMarkedWeightedCompletedCorrectedBracket D ρ p k V g rB
      (∀t,MemLp (M t) 2 μ)∧
      asepFiniteRangeMarkedNaturalMartingaleProperty D μ M∧
      asepFiniteRangeMarkedNaturalMartingaleProperty D μ (fun t a=>(M t a)^2-B t a)∧
      (∀ᵐa∂μ,B 0 a=0∧Continuous (fun t=>B t a)∧Monotone (fun t=>B t a))∧
      (∀t,∃hG:MemLp (asepFiniteRangeMarkedCompletedEnvMartingale D ρ p V g r t) 2 μ,
        Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n) (g n) t) atTop (𝓝 (hG.toLp _)))∧
      (∀ᵐa∂μ,∀T:NNReal,∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀t≤T,|asepFiniteRangeMarkedEnvMartingale D ρ p (V (r n)) (g (r n)) t a-asepFiniteRangeMarkedCompletedEnvMartingale D ρ p V g r t a|≤ε)∧
      (∀t,∃hB:MemLp (B t) 1 μ,Tendsto (fun n=>asepFiniteRangeMarkedWeightedCorrectedCylinderBracketL1Vector D hD ρ hρ hρ1 p hp hpos k (V n) (g n) (hg n) (hR n) t) atTop (𝓝 (hB.toLp _))):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  obtain ⟨r,hr,hMa,hML,hMm,hMp⟩:=asepFiniteRangeMarkedCompletedEnvMartingaleActual D hD ρ hρ hρ1 p hp hpos V g hg hR (0:Fin 2) u hU
  obtain ⟨rB,hrB,hBa,hBp⟩:=asepFiniteRangeMarkedWeightedCompletedCorrectedBracketPath D hD ρ hρ hρ1 p hp hpos k V g hg hR u hU
  let E:=asepFiniteRangeMarkedCompletedEnvMartingale D ρ p V g r
  let R:=asepFiniteRangeMarkedWeightedRawMartingale D p k
  let M:=fun t a=>R t a+E t a
  let B:=asepFiniteRangeMarkedWeightedCompletedCorrectedBracket D ρ p k V g rB
  have hB (t:NNReal):∃hB:MemLp (B t) 1 μ,Tendsto (fun n=>asepFiniteRangeMarkedWeightedCorrectedCylinderBracketL1Vector D hD ρ hρ hρ1 p hp hpos k (V n) (g n) (hg n) (hR n) t) atTop (𝓝 (hB.toLp _)):=by
    apply asepFiniteRangeMarkedWeightedCompletedBracketL1Limit D hD ρ hρ hρ1 p hp hpos k V g hg hR u hU rB hrB t
    filter_upwards [hBp] with a ha
    exact ha.2.2.2.1 t
  have hRaw:asepFiniteRangeMarkedNaturalMartingaleProperty D μ R:=by
    unfold R asepFiniteRangeMarkedWeightedRawMartingale
    apply asepFiniteRangeMarkedNaturalMartingaleFiniteSum D μ Finset.univ
    intro i _
    apply asepFiniteRangeMarkedNaturalMartingaleScale
    exact asepFiniteRangeMarkedCompensatedCountMartingale D ρ hρ hρ1 p hp i
  have hEnv:asepFiniteRangeMarkedNaturalMartingaleProperty D μ E:=by
    refine ⟨hMa,?_,hMm⟩
    intro t
    exact (hML t).choose.integrable (by norm_num)
  have hM (t:NNReal):MemLp (M t) 2 μ:=(asepFiniteRangeMarkedWeightedRawMartingaleL2 D ρ hρ hρ1 p hp hpos k t).add (hML t).choose
  have hMart:asepFiniteRangeMarkedNaturalMartingaleProperty D μ M:=asepFiniteRangeMarkedNaturalMartingaleAdd D μ R E hRaw hEnv
  refine ⟨r,rB,hr,hrB,hM,hMart,?_,?_,fun t=>⟨(hML t).choose,(hML t).choose_spec.1⟩,hMp,hB⟩
  · refine ⟨fun t=>((hMart.1 t).pow 2).sub (hBa t),?_,?_⟩
    · intro t
      exact ((memLp_two_iff_integrable_sq (hM t).aestronglyMeasurable).mp (hM t)).sub (memLp_one_iff_integrable.mp (hB t).choose)
    · intro s t hst S hS
      have hS':MeasurableSet S:=(asepFiniteRangeMarkedNaturalPastLE D) s S hS
      let F:=fun (n:ℕ) (v:NNReal)=>asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale D ρ p k (V n) (g n) v
      let C:=fun (n:ℕ) (v:NNReal)=>asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k (V n) (g n) v
      let hF:=fun n v=>asepFiniteRangeMarkedWeightedCorrectedCylinderL2 D ρ hρ hρ1 p hp hpos k (V n) (g n) v
      have hL (v:NNReal):Tendsto (fun n=>(hF n v).toLp (F n v)) atTop (𝓝 ((hM v).toLp (M v))):=by
        have H: Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n) (g n) v) atTop (𝓝 ((hML v).choose.toLp (E v))):=(hML v).choose_spec.1
        have H2:=(tendsto_const_nhds (f:=atTop) (x:=asepFiniteRangeMarkedWeightedRawMartingaleL2Vector D ρ hρ hρ1 p hp hpos k v)).add H
        simpa only [asepFiniteRangeMarkedWeightedRawMartingaleL2Vector,asepFiniteRangeMarkedCylinderMartingaleL2Vector,←MemLp.toLp_add] using H2
      have hSquare (v:NNReal):Tendsto (fun n=>∫a in S,(F n v a)^2 ∂μ) atTop (𝓝 (∫a in S,(M v a)^2 ∂μ)):=
        actualPalmL2SetSquareLimit μ S hS' _ (fun n=>hF n v) (M v) (hM v) (hL v)
      have hBracket (v:NNReal):Tendsto (fun n=>∫a in S,C n v a ∂μ) atTop (𝓝 (∫a in S,B v a ∂μ)):=
        actualPalmL1SetIntegralLimit μ S _ (fun n=>memLp_one_iff_integrable.mpr (asepFiniteRangeMarkedWeightedCorrectedBracketIntegrableMean D hD ρ hρ hρ1 p hp hpos k (V n) (g n) (hg n) (hR n) v).1) (B v) (hB v).choose (hB v).choose_spec
      have hLim (v:NNReal):Tendsto (fun n=>∫a in S,(F n v a)^2-C n v a ∂μ) atTop (𝓝 (∫a in S,(M v a)^2-B v a ∂μ)):=by
        have H:=(hSquare v).sub (hBracket v)
        rw [←integral_sub ((memLp_two_iff_integrable_sq (hM v).aestronglyMeasurable).mp (hM v)).integrableOn (memLp_one_iff_integrable.mp (hB v).choose).integrableOn] at H
        apply H.congr'
        filter_upwards [] with n
        exact (integral_sub ((memLp_two_iff_integrable_sq (hF n v).aestronglyMeasurable).mp (hF n v)).integrableOn (asepFiniteRangeMarkedWeightedCorrectedBracketIntegrableMean D hD ρ hρ hρ1 p hp hpos k (V n) (g n) (hg n) (hR n) v).1.integrableOn).symm
      apply tendsto_nhds_unique (hLim t)
      apply (hLim s).congr'
      filter_upwards [] with n
      exact ((asepFiniteRangeMarkedWeightedCorrectedCylinderBracketMartingale D hD ρ hρ hρ1 p hp hpos k (V n) (g n) (hg n) (hR n)).2.2 s t hst S hS).symm
  · filter_upwards [hBp] with a ha
    exact ⟨ha.1,ha.2.1,ha.2.2.1⟩

#print axioms asepFiniteRangeMarkedWeightedCompletedCorrectedBracketMartingale
end
end ASEPTwoPin
