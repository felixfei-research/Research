import ASEPActualPalmMarkedWeightedCorrectedCylinderBracketMartingale
import ASEPActualPalmMarkedWeightedCompletedBracketL1
import ASEPActualPalmMarkedL2SetSquareLimit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 7000000

def actualPalmMarkedWeightedRawMartingaleL2Vector (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 4→ℝ) (T:NNReal):
    Lp ℝ 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=
  (actualPalmMarkedWeightedRawMartingaleL2 ρ hρ hρ1 p hp hpos k T).toLp _

theorem actualPalmMarkedWeightedCompletedCorrectedBracketMartingale (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 4→ℝ)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (u:ActualPalmArrowL2)
    (hU:Tendsto (fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n))) atTop (𝓝 u)):
    ∃r rB:ℕ→ℕ,StrictMono r∧StrictMono rB∧
      let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
      let M:=fun t a=>actualPalmMarkedWeightedRawMartingale p k t a+actualPalmMarkedCompletedEnvMartingale ρ p V g r t a
      let B:=actualPalmMarkedWeightedCompletedCorrectedBracket ρ p k V g rB
      (∀t,MemLp (M t) 2 μ)∧
      actualPalmMarkedNaturalMartingaleProperty μ M∧
      actualPalmMarkedNaturalMartingaleProperty μ (fun t a=>(M t a)^2-B t a)∧
      (∀ᵐa∂μ,B 0 a=0∧Continuous (fun t=>B t a)∧Monotone (fun t=>B t a))∧
      (∀t,∃hG:MemLp (actualPalmMarkedCompletedEnvMartingale ρ p V g r t) 2 μ,
        Tendsto (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V n) (g n) t) atTop (𝓝 (hG.toLp _)))∧
      (∀ᵐa∂μ,∀T:NNReal,∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀t≤T,|actualPalmMarkedEnvMartingale ρ p (V (r n)) (g (r n)) t a-actualPalmMarkedCompletedEnvMartingale ρ p V g r t a|≤ε)∧
      (∀t,∃hB:MemLp (B t) 1 μ,Tendsto (fun n=>actualPalmMarkedWeightedCorrectedCylinderBracketL1Vector ρ hρ hρ1 p hp hpos k (V n) (g n) (hg n) (hR n) t) atTop (𝓝 (hB.toLp _))):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  obtain ⟨r,hr,hMa,hML,hMm,hMp⟩:=actualPalmMarkedCompletedEnvMartingaleActual ρ hρ hρ1 p hp hpos V g hg hR (0:Fin 2) u hU
  obtain ⟨rB,hrB,hBa,hBp⟩:=actualPalmMarkedWeightedCompletedCorrectedBracketPath ρ hρ hρ1 p hp hpos k V g hg hR u hU
  let E:=actualPalmMarkedCompletedEnvMartingale ρ p V g r
  let R:=actualPalmMarkedWeightedRawMartingale p k
  let M:=fun t a=>R t a+E t a
  let B:=actualPalmMarkedWeightedCompletedCorrectedBracket ρ p k V g rB
  have hB (t:NNReal):∃hB:MemLp (B t) 1 μ,Tendsto (fun n=>actualPalmMarkedWeightedCorrectedCylinderBracketL1Vector ρ hρ hρ1 p hp hpos k (V n) (g n) (hg n) (hR n) t) atTop (𝓝 (hB.toLp _)):=by
    apply actualPalmMarkedWeightedCompletedBracketL1Limit ρ hρ hρ1 p hp hpos k V g hg hR u hU rB hrB t
    filter_upwards [hBp] with a ha
    exact ha.2.2.2.1 t
  have hRaw:actualPalmMarkedNaturalMartingaleProperty μ R:=by
    unfold R actualPalmMarkedWeightedRawMartingale
    apply actualPalmMarkedNaturalMartingaleFiniteSum μ Finset.univ
    intro i _
    apply actualPalmMarkedNaturalMartingaleScale
    exact actualPalmMarkedCompensatedCountMartingale ρ hρ hρ1 p hp hpos i
  have hEnv:actualPalmMarkedNaturalMartingaleProperty μ E:=by
    refine ⟨hMa,?_,hMm⟩
    intro t
    exact (hML t).choose.integrable (by norm_num)
  have hM (t:NNReal):MemLp (M t) 2 μ:=(actualPalmMarkedWeightedRawMartingaleL2 ρ hρ hρ1 p hp hpos k t).add (hML t).choose
  have hMart:actualPalmMarkedNaturalMartingaleProperty μ M:=actualPalmMarkedNaturalMartingaleAdd μ R E hRaw hEnv
  refine ⟨r,rB,hr,hrB,hM,hMart,?_,?_,fun t=>⟨(hML t).choose,(hML t).choose_spec.1⟩,hMp,hB⟩
  · refine ⟨fun t=>((hMart.1 t).pow 2).sub (hBa t),?_,?_⟩
    · intro t
      exact ((memLp_two_iff_integrable_sq (hM t).aestronglyMeasurable).mp (hM t)).sub (memLp_one_iff_integrable.mp (hB t).choose)
    · intro s t hst S hS
      have hS':MeasurableSet S:=actualPalmMarkedNaturalPastLE s S hS
      let F:=fun (n:ℕ) (v:NNReal)=>actualPalmMarkedWeightedCorrectedCylinderMartingale ρ p k (V n) (g n) v
      let C:=fun (n:ℕ) (v:NNReal)=>actualPalmMarkedWeightedCorrectedCylinderBracket ρ p k (V n) (g n) v
      let hF:=fun n v=>actualPalmMarkedWeightedCorrectedCylinderL2 ρ hρ hρ1 p hp hpos k (V n) (g n) v
      have hL (v:NNReal):Tendsto (fun n=>(hF n v).toLp (F n v)) atTop (𝓝 ((hM v).toLp (M v))):=by
        have H: Tendsto (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V n) (g n) v) atTop (𝓝 ((hML v).choose.toLp (E v))):=(hML v).choose_spec.1
        have H2:=(tendsto_const_nhds (f:=atTop) (x:=actualPalmMarkedWeightedRawMartingaleL2Vector ρ hρ hρ1 p hp hpos k v)).add H
        simpa only [actualPalmMarkedWeightedRawMartingaleL2Vector,actualPalmMarkedCylinderMartingaleL2Vector,←MemLp.toLp_add] using H2
      have hSquare (v:NNReal):Tendsto (fun n=>∫a in S,(F n v a)^2 ∂μ) atTop (𝓝 (∫a in S,(M v a)^2 ∂μ)):=
        actualPalmL2SetSquareLimit μ S hS' _ (fun n=>hF n v) (M v) (hM v) (hL v)
      have hBracket (v:NNReal):Tendsto (fun n=>∫a in S,C n v a ∂μ) atTop (𝓝 (∫a in S,B v a ∂μ)):=
        actualPalmL1SetIntegralLimit μ S _ (fun n=>memLp_one_iff_integrable.mpr (actualPalmMarkedWeightedCorrectedBracketIntegrableMean ρ hρ hρ1 p hp hpos k (V n) (g n) (hg n) (hR n) v).1) (B v) (hB v).choose (hB v).choose_spec
      have hLim (v:NNReal):Tendsto (fun n=>∫a in S,(F n v a)^2-C n v a ∂μ) atTop (𝓝 (∫a in S,(M v a)^2-B v a ∂μ)):=by
        have H:=(hSquare v).sub (hBracket v)
        rw [←integral_sub ((memLp_two_iff_integrable_sq (hM v).aestronglyMeasurable).mp (hM v)).integrableOn (memLp_one_iff_integrable.mp (hB v).choose).integrableOn] at H
        apply H.congr'
        filter_upwards [] with n
        exact (integral_sub ((memLp_two_iff_integrable_sq (hF n v).aestronglyMeasurable).mp (hF n v)).integrableOn (actualPalmMarkedWeightedCorrectedBracketIntegrableMean ρ hρ hρ1 p hp hpos k (V n) (g n) (hg n) (hR n) v).1.integrableOn).symm
      apply tendsto_nhds_unique (hLim t)
      apply (hLim s).congr'
      filter_upwards [] with n
      exact ((actualPalmMarkedWeightedCorrectedCylinderBracketMartingale ρ hρ hρ1 p hp hpos k (V n) (g n) (hg n) (hR n)).2.2 s t hst S hS).symm
  · filter_upwards [hBp] with a ha
    exact ⟨ha.1,ha.2.1,ha.2.2.1⟩

#print axioms actualPalmMarkedWeightedCompletedCorrectedBracketMartingale
end
end ASEPTwoPin
