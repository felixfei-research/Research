import ASEPFiniteRangeMarkedL2AdaptiveLimitMartingale
import ASEPActualPalmMarkedCompletedEnvMartingaleActual
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeMarkedCorrectedTerminalVariance (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (k:Fin 2) (T:NNReal) (u:(ASEPFiniteRangeArrowL2 D))
    (M:Lp ℝ 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp))
    (hM:‖M‖^2=(T:ℝ)*‖u‖^2)
    (hCross:inner ℝ (asepFiniteRangeMarkedAxisRawMartingaleL2Vector D ρ hρ hρ1 p hp hpos k T) M=
      (T:ℝ)*(inner ℂ (asepFiniteRangeRawTagArrowField ρ D p k) u).re):
    ‖asepFiniteRangeMarkedAxisRawMartingaleL2Vector D ρ hρ hρ1 p hp hpos k T+M‖^2=
      (T:ℝ)*‖asepFiniteRangeRawTagArrowField ρ D p k+u‖^2:=by
  let R:=asepFiniteRangeMarkedAxisRawMartingaleL2Vector D ρ hρ hρ1 p hp hpos k T
  let a:=asepFiniteRangeRawTagArrowField ρ D p k
  have hR:‖R‖^2=(T:ℝ)*‖a‖^2:=by
    unfold R
    unfold asepFiniteRangeMarkedAxisRawMartingaleL2Vector
    rw [actualPalmRealLpSquareIntegral]
    simp_rw [sq]
    rw [asepFiniteRangeMarkedRawAxisCovarianceExact D hD ρ hρ hρ1 p hp k k T]
    have he:(inner ℂ a a).re=‖a‖^2:=inner_self_eq_norm_sq (𝕜:=ℂ) a
    change (T:ℝ)*(inner ℂ a a).re=(T:ℝ)*(‖a‖*‖a‖)
    rw [he];ring
  change ‖R+M‖^2=(T:ℝ)*‖a+u‖^2
  rw [norm_add_sq_real,norm_add_sq (𝕜:=ℂ)]
  change _=(T:ℝ)*(‖a‖^2+2*(inner ℂ a u).re+‖u‖^2)
  rw [hR,hM,hCross]
  ring


#print axioms asepFiniteRangeMarkedCorrectedTerminalVariance

theorem asepFiniteRangeMarkedCompletedEnvMartingaleActual (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hReal:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (k:Fin 2) (u:(ASEPFiniteRangeArrowL2 D))
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))) atTop (𝓝 u)):
    ∃r:ℕ→ℕ,StrictMono r∧
      let M:=asepFiniteRangeMarkedCompletedEnvMartingale D ρ p V g r
      let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
      (∀t,@StronglyMeasurable (ASEPFiniteRangeMarkedRealTimePath D) ℝ _ ((asepFiniteRangeMarkedNaturalPast D) t) (M t))∧
      (∀t,∃hG:MemLp (M t) 2 μ,
        Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n) (g n) t) atTop (𝓝 (hG.toLp (M t)))∧
        ‖hG.toLp (M t)‖^2=(t:ℝ)*‖u‖^2∧
        ‖asepFiniteRangeMarkedAxisRawMartingaleL2Vector D ρ hρ hρ1 p hp hpos k t+hG.toLp (M t)‖^2=
          (t:ℝ)*‖asepFiniteRangeRawTagArrowField ρ D p k+u‖^2)∧
      (∀s t:NNReal,s≤t→∀B:Set (ASEPFiniteRangeMarkedRealTimePath D),@MeasurableSet _ ((asepFiniteRangeMarkedNaturalPast D) s) B→
        (∫a in B,M t a ∂μ)=∫a in B,M s a ∂μ)∧
      ∀ᵐa∂μ,∀T:NNReal,∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀t≤T,
        |asepFiniteRangeMarkedEnvMartingale D ρ p (V (r n)) (g (r n)) t a-M t a|≤ε:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  have hC:=asepFiniteRangeMarkedCylinderArrowLimitEnergyCauchy D hD ρ hρ hρ1 p hp hpos V g hg u hU
  obtain ⟨r,hr,hA⟩:=asepFiniteRangeMarkedEnergyCauchyUniformPathLimit D hD ρ hρ hρ1 p hp hpos V g hg hReal hC
  let M:=asepFiniteRangeMarkedCompletedEnvMartingale D ρ p V g r
  have hL:∀t:NNReal,∃hG:MemLp (M t) 2 μ,
    Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n) (g n) t) atTop (𝓝 (hG.toLp (M t)))∧
    ‖hG.toLp (M t)‖^2=(t:ℝ)*‖u‖^2∧
    ‖asepFiniteRangeMarkedAxisRawMartingaleL2Vector D ρ hρ hρ1 p hp hpos k t+hG.toLp (M t)‖^2=(t:ℝ)*‖asepFiniteRangeRawTagArrowField ρ D p k+u‖^2:=by
    intro t
    obtain ⟨Mt,hMt,hN,hCross⟩:=asepFiniteRangeMarkedCylinderL2ArrowLimitCovariance D hD ρ hρ hρ1 p hp hpos k V g hg hReal u hU t
    have hAE:∀ᵐa∂μ,CauchySeq (fun n=>asepFiniteRangeMarkedEnvMartingale D ρ p (V (r n)) (g (r n)) t a):=by
      filter_upwards [hA] with a ha
      exact ha.1 t
    obtain ⟨hG,hEq⟩:=asepFiniteRangeMarkedCompletedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos V g r t Mt (hMt.comp hr.tendsto_atTop) hAE
    change MemLp (M t) 2 μ at hG
    change hG.toLp (M t)=Mt at hEq
    refine ⟨hG,?_⟩
    rw [hEq]
    exact ⟨hMt,hN,asepFiniteRangeMarkedCorrectedTerminalVariance D hD ρ hρ hρ1 p hp hpos k t u Mt hN hCross⟩
  refine ⟨r,hr,fun t=>asepFiniteRangeMarkedCompletedEnvMartingaleAdapted D ρ p V g r t,hL,?_,?_⟩
  · intro s t hst B hB
    obtain ⟨hGs,hLs,_,_⟩:=hL s
    obtain ⟨hGt,hLt,_,_⟩:=hL t
    have hB':MeasurableSet B:=(asepFiniteRangeMarkedNaturalPastLE D) s B hB
    have Hs:=actualPalmL2SetIntegralLimit μ B hB' (fun n=>asepFiniteRangeMarkedEnvMartingale D ρ p (V n) (g n) s)
      (fun n=>asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos (V n) (g n) s) (M s) hGs hLs
    have Ht:=actualPalmL2SetIntegralLimit μ B hB' (fun n=>asepFiniteRangeMarkedEnvMartingale D ρ p (V n) (g n) t)
      (fun n=>asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos (V n) (g n) t) (M t) hGt hLt
    apply tendsto_nhds_unique Ht
    apply Hs.congr'
    filter_upwards [] with n
    exact ((asepFiniteRangeMarkedEnvCylinderMartingale D ρ hρ hρ1 p hp hpos (V n) (g n) (hg n)).2.2 s t hst B hB).symm
  · filter_upwards [hA] with a ha
    exact ha.2

#print axioms asepFiniteRangeMarkedCompletedEnvMartingaleActual
end
end ASEPTwoPin
