import ASEPActualPalmMarkedAdaptivePointwiseLimit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmL2PointwiseLimitAE {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (F:ℕ→Ω→ℝ) (hF:∀n,MemLp (F n) 2 μ) (G:Ω→ℝ) (M:Lp ℝ 2 μ)
    (hL:Tendsto (fun n=>(hF n).toLp (F n)) atTop (𝓝 M))
    (hAE:∀ᵐa∂μ,Tendsto (fun n=>F n a) atTop (𝓝 (G a))):
    G=ᶠ[ae μ] (M:Ω→ℝ):=by
  haveI:Fact (1≤(2:ℝ≥0∞)):=⟨by norm_num⟩
  obtain ⟨r,hr,H⟩:=(tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  have hC:∀ᵐa∂μ,∀n,((hF n).toLp (F n)) a=F n a:=by
    rw [ae_all_iff];intro n;exact (hF n).coeFn_toLp
  filter_upwards [H,hC,hAE] with a ha hEq hT
  have H1:Tendsto (fun n=>F (r n) a) atTop (𝓝 (M a)):=ha.congr' (Eventually.of_forall fun n=>hEq (r n))
  exact tendsto_nhds_unique (hT.comp hr.tendsto_atTop) H1

theorem actualPalmL2SetIntegralInner {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
    (B:Set Ω) (hB:MeasurableSet B) (f:Ω→ℝ) (hf:MemLp f 2 μ):
    let H:MemLp (B.indicator (fun _:Ω=>(1:ℝ))) 2 μ:=(memLp_const _).indicator hB
    inner ℝ (H.toLp _) (hf.toLp f)=∫a in B,f a ∂μ:=by
  dsimp only
  rw [L2.inner_def,←integral_indicator hB]
  apply integral_congr_ae
  filter_upwards [((memLp_const (μ:=μ) (p:=2) (1:ℝ)).indicator hB).coeFn_toLp,hf.coeFn_toLp] with a h1 h2
  rw [h1,h2]
  by_cases ha:a∈B <;> simp [RCLike.inner_apply,ha]

theorem actualPalmL2SetIntegralLimit {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
    (B:Set Ω) (hB:MeasurableSet B) (F:ℕ→Ω→ℝ) (hF:∀n,MemLp (F n) 2 μ) (G:Ω→ℝ) (hG:MemLp G 2 μ)
    (hL:Tendsto (fun n=>(hF n).toLp (F n)) atTop (𝓝 (hG.toLp G))):
    Tendsto (fun n=>∫a in B,F n a ∂μ) atTop (𝓝 (∫a in B,G a ∂μ)):=by
  let H:MemLp (B.indicator (fun _:Ω=>(1:ℝ))) 2 μ:=(memLp_const _).indicator hB
  have h:=tendsto_const_nhds.inner hL (𝕜:=ℝ) (x:=H.toLp _)
  change Tendsto (fun n=>inner ℝ (H.toLp _) ((hF n).toLp (F n))) atTop (𝓝 (inner ℝ (H.toLp _) (hG.toLp G))) at h
  simp_rw [actualPalmL2SetIntegralInner μ B hB] at h
  exact h

theorem actualPalmMarkedCompletedEnvMartingaleL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r:ℕ→ℕ) (t:NNReal)
    (M:Lp ℝ 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp))
    (hL:Tendsto (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V (r n)) (g (r n)) t) atTop (𝓝 M))
    (hAE:∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      CauchySeq (fun n=>actualPalmMarkedEnvMartingale ρ p (V (r n)) (g (r n)) t a)):
    ∃hG:MemLp (actualPalmMarkedCompletedEnvMartingale ρ p V g r t) 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp),
      hG.toLp (actualPalmMarkedCompletedEnvMartingale ρ p V g r t)=M:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let F:=fun n=>actualPalmMarkedEnvMartingale ρ p (V (r n)) (g (r n)) t
  let G:=actualPalmMarkedCompletedEnvMartingale ρ p V g r t
  have hF:∀n,MemLp (F n) 2 μ:=fun n=>actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos _ _ t
  have hP:∀ᵐa∂μ,Tendsto (fun n=>F n a) atTop (𝓝 (G a)):=by
    filter_upwards [hAE] with a ha
    exact actualPalmPointwiseRealLimitTendsto F a ha
  have hEq:=actualPalmL2PointwiseLimitAE μ F hF G M hL hP
  have hG:MemLp G 2 μ:=(Lp.memLp M).ae_eq hEq.symm
  refine ⟨hG,?_⟩
  have hE: (Lp.memLp M).toLp (M:ActualPalmMarkedRealTimePath→ℝ)=M :=Lp.toLp_coeFn M (Lp.memLp M)
  exact (MemLp.toLp_congr hG (Lp.memLp M) hEq).trans hE

#print axioms actualPalmL2PointwiseLimitAE
#print axioms actualPalmL2SetIntegralInner
#print axioms actualPalmL2SetIntegralLimit
#print axioms actualPalmMarkedCompletedEnvMartingaleL2
end
end ASEPTwoPin
