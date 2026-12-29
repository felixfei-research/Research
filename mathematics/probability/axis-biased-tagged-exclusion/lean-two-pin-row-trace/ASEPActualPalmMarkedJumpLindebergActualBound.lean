import ASEPActualPalmMarkedJumpLindebergMajorant
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 8000000

theorem actualPalmMarkedMartingaleGridLiminfMeasurable (M:NNReal→ActualPalmMarkedRealTimePath→ℝ)
    (hM:∀t,@StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast t) (M t)) (T:NNReal) (N:ℕ):
    Measurable (actualPalmMartingaleGridSquareLiminf M T N):=by
  unfold actualPalmMartingaleGridSquareLiminf
  apply Measurable.liminf
  intro m
  apply Measurable.ennreal_ofReal
  apply Finset.measurable_sum
  intro i _
  exact (((hM _).mono (actualPalmMarkedNaturalPastLE _)).measurable.sub ((hM _).mono (actualPalmMarkedNaturalPastLE _)).measurable).pow_const 2

theorem actualPalmMarkedCorrectedJumpLindebergActualBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (u:ActualPalmArrowL2)
    (hU:Tendsto (fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n))) atTop (𝓝 u))
    (M:NNReal→ActualPalmMarkedRealTimePath→ℝ)
    (hM:actualPalmMarkedNaturalMartingaleProperty (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp) M)
    (hL:∀t,∃hG:MemLp (M t) 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp),
      Tendsto (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V n) (g n) t) atTop (𝓝 (hG.toLp _)))
    (hRc:∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:ℝ,0≤t→
      Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[≥] t) (𝓝 (M t.toNNReal a)))
    (hLc:∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:ℝ,0<t→∃L:ℝ,
      Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[<] t) (𝓝 L))
    (n:ℕ) (T:NNReal) (hT:0<T) (δ:ℝ)
    (hδ:2*((∑i:Fin 4,|actualPalmMarkedAxisJumpWeight k i|)+2*‖actualPalmMarkedEnvCylinder ρ (V n) (g n)‖)<δ):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    let X:=fun t a=>actualPalmMarkedAxisRawMartingale p k t a+M t a
    let G:=actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos
    let q:=actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n)
    ∃H:ActualPalmMarkedRealTimePath→ℝ≥0∞,Measurable H∧
      (∀ᵐa∂μ,ENNReal.ofReal ((T:ℝ)⁻¹)*actualPalmLargeJumpSquareSum (fun t=>X t a) T δ≤H a)∧
      (∫⁻a,H a ∂μ)≤ENNReal.ofReal (4*‖G q-u‖^2):=by
  dsimp only
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let G:=actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos
  let q:=actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n)
  let C:=actualPalmMarkedEnvMartingale ρ p (V n) (g n)
  let D:=fun t a=>M t a-C t a
  let R:=actualPalmMarkedAxisRawMartingale p k
  let X:=fun t a=>R t a+M t a
  let Y:=actualPalmMarkedCorrectedCylinderMartingale ρ p k (V n) (g n)
  let K:ℝ:=(∑i:Fin 4,|actualPalmMarkedAxisJumpWeight k i|)+2*‖actualPalmMarkedEnvCylinder ρ (V n) (g n)‖
  have hK:0≤K:=add_nonneg (Finset.sum_nonneg fun _ _=>abs_nonneg _) (by positivity)
  have hD:actualPalmMarkedNaturalMartingaleProperty μ D:=by
    have hC:=actualPalmMarkedEnvCylinderMartingale ρ hρ hρ1 p hp hpos (V n) (g n) (hg n)
    refine ⟨fun t=>(hM.1 t).sub (hC.1 t),fun t=>(hM.2.1 t).sub (hC.2.1 t),?_⟩
    intro s t hst S hS
    unfold D C
    rw [integral_sub (hM.2.1 t).integrableOn (hC.2.1 t).integrableOn,integral_sub (hM.2.1 s).integrableOn (hC.2.1 s).integrableOn,
      hM.2.2 s t hst S hS,hC.2.2 s t hst S hS]
  have hDL (t:NNReal):MemLp (D t) 2 μ:=(hL t).choose.sub (actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos (V n) (g n) t)
  obtain ⟨N,hN⟩:=exists_nat_ge T
  let H:=fun a=>ENNReal.ofReal ((T:ℝ)⁻¹)*4*actualPalmMartingaleGridSquareLiminf D T N a
  refine ⟨H,measurable_const.mul (actualPalmMarkedMartingaleGridLiminfMeasurable D hD.1 T N),?_,?_⟩
  · have hRawR:∀ᵐa∂μ,∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>R v.toNNReal a) (𝓝[≥] t) (𝓝 (R t.toNNReal a)):=by
      -- Each count is right continuous and each cumulative rate is continuous.
      have hRate:∀ᵐa∂μ,∀i:Fin 4,∀t:NNReal,actualPalmMarkedAdaptedCumulativeRate p i t a=actualPalmMarkedIntegratedRate p i 0 t a:=by
        rw [ae_all_iff];exact fun i=>actualPalmMarkedAdaptedCumulativeRateExactAllAE ρ hρ hρ1 p hp hpos i
      filter_upwards [hRate] with a hRate
      intro t ht
      let w:=actualPalmMarkedAxisJumpWeight k
      have hC (i:Fin 4):Tendsto (fun v:ℝ=>(actualPalmMarkedCountRegularization a v.toNNReal i:ℝ)) (𝓝[≥] t) (𝓝 (actualPalmMarkedCountRegularization a t.toNNReal i:ℝ)):=by
        have H:=((continuous_of_discreteTopology (f:=fun n:ℕ=>(n:ℝ))).comp (continuous_apply i)).continuousAt.tendsto.comp (actualPalmMarkedCountRealRightContinuous a t ht)
        exact H
      have hI (i:Fin 4):Tendsto (fun v:ℝ=>actualPalmMarkedIntegratedRate p i 0 v.toNNReal a) (𝓝[≥] t) (𝓝 (actualPalmMarkedIntegratedRate p i 0 t.toNNReal a)):=
        ((actualPalmMarkedCumulativeRateLipschitz p hp i a).continuous.comp continuous_real_toNNReal).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have H:=tendsto_finset_sum (Finset.univ:Finset (Fin 4)) (fun i _=>((hC i).sub (hI i)).const_mul (w i))
      unfold R actualPalmMarkedAxisRawMartingale actualPalmMarkedCompensatedCount
      simp_rw [hRate]
      exact H
    filter_upwards [hRc,hLc,hRawR,actualPalmMarkedRawJumpLeftBound ρ hρ hρ1 p hp hpos k,
      actualPalmMarkedEnvMartingaleRightContinuousAE ρ hρ hρ1 p hp hpos (V n) (g n),
      actualPalmMarkedCorrectedCylinderJumpLeftBound ρ hρ hρ1 p hp hpos k (V n) (g n)] with a hMR hML hRR hRL hCR hCL
    have hXR (t:NNReal) (ht:0<t):Tendsto (fun v:ℝ=>X v.toNNReal a) (𝓝[≥] (t:ℝ)) (𝓝 (X t a)):=by
      simpa [X,R] using (hRR (t:ℝ) t.2).add (hMR (t:ℝ) t.2)
    have hYR (t:NNReal) (ht:0<t):Tendsto (fun v:ℝ=>Y v.toNNReal a) (𝓝[≥] (t:ℝ)) (𝓝 (Y t a)):=by
      simpa [Y,R,actualPalmMarkedCorrectedCylinderMartingale] using (hRR (t:ℝ) t.2).add (hCR (t:ℝ) t.2)
    have hXL (t:NNReal) (ht:0<t):∃L:ℝ,Tendsto (fun v:ℝ=>X v.toNNReal a) (𝓝[<] (t:ℝ)) (𝓝 L):=by
      obtain ⟨x,hx,_⟩:=hRL (t:ℝ) (by exact_mod_cast ht)
      obtain ⟨y,hy⟩:=hML (t:ℝ) (by exact_mod_cast ht)
      exact ⟨x+y,hx.add hy⟩
    have hYL (t:NNReal) (ht:0<t):∃L:ℝ,Tendsto (fun v:ℝ=>Y v.toNNReal a) (𝓝[<] (t:ℝ)) (𝓝 L):=by
      obtain ⟨x,hx,_⟩:=hCL (t:ℝ) (by exact_mod_cast ht)
      exact ⟨x,hx⟩
    have hYB (t:NNReal) (ht:0<t):|actualPalmRealJump (fun v=>Y v a) t|≤K:=by
      obtain ⟨x,hx,hX⟩:=hCL (t:ℝ) (by exact_mod_cast ht)
      unfold actualPalmRealJump actualPalmRealLeftValue
      rw [hx.limUnder_eq]
      rw [Real.toNNReal_coe] at hX;exact hX
    have hMajor:=actualPalmLargeJumpSquareMajorant (fun t=>X t a) (fun t=>Y t a) T N hN δ K hK hδ hXR hYR hXL hYL hYB
    have hEq:(fun t=>X t a-Y t a)=fun t=>D t a:=by funext t;unfold X Y D R C actualPalmMarkedCorrectedCylinderMartingale;ring
    change actualPalmLargeJumpSquareSum (fun t=>X t a) T δ≤4*actualPalmMartingaleGridSquareLiminf (fun t _=>X t a-Y t a) T N a at hMajor
    have hm:actualPalmMartingaleGridSquareLiminf (fun t _=>X t a-Y t a) T N a=actualPalmMartingaleGridSquareLiminf D T N a:=by
      unfold actualPalmMartingaleGridSquareLiminf
      simp_rw [show ∀t,X t a-Y t a=D t a from congrFun hEq]
    rw [hm] at hMajor
    exact (mul_le_mul_left' hMajor _).trans_eq (by unfold H;rw [mul_assoc])
  · have hE:=actualPalmMarkedMartingaleGridEnergyLiminf μ D hD hDL T N hN
    have hDmean:(∫a,(D T a)^2 ∂μ)=(T:ℝ)*‖G q-u‖^2:=by
      have hEq:(∫a,(D T a)^2 ∂μ)=∫a,(C T a-M T a)^2 ∂μ:=integral_congr_ae (Eventually.of_forall fun a=>by unfold D;ring)
      rw [hEq]
      exact actualPalmMarkedPhysicalMartingaleLimitDistance ρ hρ hρ1 p hp hpos V g hg hR u hU T (M T) (hL T).choose (hL T).choose_spec n
    rw [hDmean] at hE
    unfold H
    rw [lintegral_const_mul' _ _ (by finiteness)]
    apply (mul_le_mul_left' hE _).trans_eq
    rw [←ENNReal.ofReal_ofNat 4,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hT':0<(T:ℝ):=by exact_mod_cast hT
    field_simp
    ring

#print axioms actualPalmMarkedMartingaleGridLiminfMeasurable
#print axioms actualPalmMarkedCorrectedJumpLindebergActualBound
end
end ASEPTwoPin
