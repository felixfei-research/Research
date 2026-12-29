import ASEPFiniteRangeMarkedMartingaleGridEnergyLiminf
import ASEPActualPalmMarkedJumpLindebergActualBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 8000000

theorem asepFiniteRangeMarkedMartingaleGridLiminfMeasurable (D:Finset Site) (M:NNReal→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ)
    (hM:∀t,@StronglyMeasurable _ _ _ ((asepFiniteRangeMarkedNaturalPast D) t) (M t)) (T:NNReal) (N:ℕ):
    Measurable (asepFiniteRangeMartingaleGridSquareLiminf D M T N):=by
  unfold asepFiniteRangeMartingaleGridSquareLiminf
  apply Measurable.liminf
  intro m
  apply Measurable.ennreal_ofReal
  apply Finset.measurable_sum
  intro i _
  exact (((hM _).mono ((asepFiniteRangeMarkedNaturalPastLE D) _)).measurable.sub ((hM _).mono ((asepFiniteRangeMarkedNaturalPastLE D) _)).measurable).pow_const 2

theorem asepFiniteRangeMarkedCorrectedJumpLindebergActualBound (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:Fin 2)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (u:(ASEPFiniteRangeArrowL2 D))
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))) atTop (𝓝 u))
    (M:NNReal→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ)
    (hM:asepFiniteRangeMarkedNaturalMartingaleProperty D (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp) M)
    (hL:∀t,∃hG:MemLp (M t) 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp),
      Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n) (g n) t) atTop (𝓝 (hG.toLp _)))
    (hRc:∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:ℝ,0≤t→
      Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[≥] t) (𝓝 (M t.toNNReal a)))
    (hLc:∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:ℝ,0<t→∃L:ℝ,
      Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[<] t) (𝓝 L))
    (n:ℕ) (T:NNReal) (hT:0<T) (δ:ℝ)
    (hδ:2*((∑i:{z:Site // z∈D},|asepFiniteRangeMarkedAxisJumpWeight D k i|)+2*‖asepFiniteRangeMarkedEnvCylinder D ρ (V n) (g n)‖)<δ):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let X:=fun t a=>asepFiniteRangeMarkedAxisRawMartingale D p k t a+M t a
    let G:=asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos
    let q:=asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n)
    ∃H:(ASEPFiniteRangeMarkedRealTimePath D)→ℝ≥0∞,Measurable H∧
      (∀ᵐa∂μ,ENNReal.ofReal ((T:ℝ)⁻¹)*actualPalmLargeJumpSquareSum (fun t=>X t a) T δ≤H a)∧
      (∫⁻a,H a ∂μ)≤ENNReal.ofReal (4*‖G q-u‖^2):=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let G:=asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos
  let q:=asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n)
  let C:=asepFiniteRangeMarkedEnvMartingale D ρ p (V n) (g n)
  let R0:=fun t a=>M t a-C t a
  let R:=asepFiniteRangeMarkedAxisRawMartingale D p k
  let X:=fun t a=>R t a+M t a
  let Y:=asepFiniteRangeMarkedCorrectedCylinderMartingale D ρ p k (V n) (g n)
  let K:ℝ:=(∑i:{z:Site // z∈D},|asepFiniteRangeMarkedAxisJumpWeight D k i|)+2*‖asepFiniteRangeMarkedEnvCylinder D ρ (V n) (g n)‖
  have hK:0≤K:=add_nonneg (Finset.sum_nonneg fun _ _=>abs_nonneg _) (by positivity)
  have hMD:asepFiniteRangeMarkedNaturalMartingaleProperty D μ R0:=by
    have hC:=asepFiniteRangeMarkedEnvCylinderMartingale D ρ hρ hρ1 p hp hpos (V n) (g n) (hg n)
    refine ⟨fun t=>(hM.1 t).sub (hC.1 t),fun t=>(hM.2.1 t).sub (hC.2.1 t),?_⟩
    intro s t hst S hS
    unfold R0 C
    rw [integral_sub (hM.2.1 t).integrableOn (hC.2.1 t).integrableOn,integral_sub (hM.2.1 s).integrableOn (hC.2.1 s).integrableOn,
      hM.2.2 s t hst S hS,hC.2.2 s t hst S hS]
  have hDL (t:NNReal):MemLp (R0 t) 2 μ:=(hL t).choose.sub (asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos (V n) (g n) t)
  obtain ⟨N,hN⟩:=exists_nat_ge T
  let H:=fun a=>ENNReal.ofReal ((T:ℝ)⁻¹)*4*asepFiniteRangeMartingaleGridSquareLiminf D R0 T N a
  refine ⟨H,measurable_const.mul (asepFiniteRangeMarkedMartingaleGridLiminfMeasurable D R0 hMD.1 T N),?_,?_⟩
  · have hRawR:∀ᵐa∂μ,∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>R v.toNNReal a) (𝓝[≥] t) (𝓝 (R t.toNNReal a)):=by
      -- Each count is right continuous and each cumulative rate is continuous.
      have hRate:∀ᵐa∂μ,∀i:{z:Site // z∈D},∀t:NNReal,asepFiniteRangeMarkedAdaptedCumulativeRate D p i t a=asepFiniteRangeMarkedIntegratedRate D p i 0 t a:=by
        rw [ae_all_iff];exact fun i=>asepFiniteRangeMarkedAdaptedCumulativeRateExactAllAE D ρ hρ hρ1 p hp i
      filter_upwards [hRate] with a hRate
      intro t ht
      let w:=asepFiniteRangeMarkedAxisJumpWeight D k
      have hC (i:{z:Site // z∈D}):Tendsto (fun v:ℝ=>(asepFiniteRangeMarkedCountRegularization D a v.toNNReal i:ℝ)) (𝓝[≥] t) (𝓝 (asepFiniteRangeMarkedCountRegularization D a t.toNNReal i:ℝ)):=by
        have H:=((continuous_of_discreteTopology (f:=fun n:ℕ=>(n:ℝ))).comp (continuous_apply i)).continuousAt.tendsto.comp (asepFiniteRangeMarkedCountRealRightContinuous D a t ht)
        exact H
      have hI (i:{z:Site // z∈D}):Tendsto (fun v:ℝ=>asepFiniteRangeMarkedIntegratedRate D p i 0 v.toNNReal a) (𝓝[≥] t) (𝓝 (asepFiniteRangeMarkedIntegratedRate D p i 0 t.toNNReal a)):=
        ((asepFiniteRangeMarkedCumulativeRateLipschitz D p hp i a).continuous.comp continuous_real_toNNReal).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have H:=tendsto_finset_sum (Finset.univ:Finset ({z:Site // z∈D})) (fun i _=>((hC i).sub (hI i)).const_mul (w i))
      unfold R asepFiniteRangeMarkedAxisRawMartingale asepFiniteRangeMarkedCompensatedCount
      simp_rw [hRate]
      exact H
    filter_upwards [hRc,hLc,hRawR,asepFiniteRangeMarkedRawJumpLeftBound D ρ hρ hρ1 p hp hpos k,
      asepFiniteRangeMarkedEnvMartingaleRightContinuousAE D ρ hρ hρ1 p hp hpos (V n) (g n),
      asepFiniteRangeMarkedCorrectedCylinderJumpLeftBound D ρ hρ hρ1 p hp hpos k (V n) (g n)] with a hMR hML hRR hRL hCR hCL
    have hXR (t:NNReal) (ht:0<t):Tendsto (fun v:ℝ=>X v.toNNReal a) (𝓝[≥] (t:ℝ)) (𝓝 (X t a)):=by
      simpa [X,R] using (hRR (t:ℝ) t.2).add (hMR (t:ℝ) t.2)
    have hYR (t:NNReal) (ht:0<t):Tendsto (fun v:ℝ=>Y v.toNNReal a) (𝓝[≥] (t:ℝ)) (𝓝 (Y t a)):=by
      simpa [Y,R,asepFiniteRangeMarkedCorrectedCylinderMartingale] using (hRR (t:ℝ) t.2).add (hCR (t:ℝ) t.2)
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
    have hEq:(fun t=>X t a-Y t a)=fun t=>R0 t a:=by funext t;unfold X Y R0 R C asepFiniteRangeMarkedCorrectedCylinderMartingale;ring
    change actualPalmLargeJumpSquareSum (fun t=>X t a) T δ≤4*asepFiniteRangeMartingaleGridSquareLiminf D (fun t _=>X t a-Y t a) T N a at hMajor
    have hm:asepFiniteRangeMartingaleGridSquareLiminf D (fun t _=>X t a-Y t a) T N a=asepFiniteRangeMartingaleGridSquareLiminf D R0 T N a:=by
      unfold asepFiniteRangeMartingaleGridSquareLiminf
      simp_rw [show ∀t,X t a-Y t a=R0 t a from congrFun hEq]
    rw [hm] at hMajor
    exact (mul_le_mul_left' hMajor _).trans_eq (by unfold H;rw [mul_assoc])
  · have hE:=asepFiniteRangeMarkedMartingaleGridEnergyLiminf D μ R0 hMD hDL T N hN
    have hDmean:(∫a,(R0 T a)^2 ∂μ)=(T:ℝ)*‖G q-u‖^2:=by
      have hEq:(∫a,(R0 T a)^2 ∂μ)=∫a,(C T a-M T a)^2 ∂μ:=integral_congr_ae (Eventually.of_forall fun a=>by unfold R0;ring)
      rw [hEq]
      exact asepFiniteRangeMarkedPhysicalMartingaleLimitDistance D hD ρ hρ hρ1 p hp hpos V g hg hR u hU T (M T) (hL T).choose (hL T).choose_spec n
    rw [hDmean] at hE
    unfold H
    rw [lintegral_const_mul' _ _ (by finiteness)]
    apply (mul_le_mul_left' hE _).trans_eq
    rw [←ENNReal.ofReal_ofNat 4,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hT':0<(T:ℝ):=by exact_mod_cast hT
    field_simp
    ring

#print axioms asepFiniteRangeMarkedMartingaleGridLiminfMeasurable
#print axioms asepFiniteRangeMarkedCorrectedJumpLindebergActualBound
end
end ASEPTwoPin
