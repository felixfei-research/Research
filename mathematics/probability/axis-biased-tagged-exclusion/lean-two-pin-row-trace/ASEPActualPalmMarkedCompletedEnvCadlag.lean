import ASEPActualPalmMarkedCompletedEnvRightContinuous
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmMarkedEnvMartingaleLeftLimitAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ):
    ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:ℝ,0<t→∃L:ℝ,
      Tendsto (fun v:ℝ=>actualPalmMarkedEnvMartingale ρ p V g v.toNNReal a) (𝓝[<] t) (𝓝 L):=by
  filter_upwards [actualPalmMarkedEnvRegularizationAERealCadlag ρ hρ hρ1 p hp hpos,
    actualPalmMarkedAdaptedEnvCylinderIntegralExactAllAE ρ hρ hρ1 p hp hpos (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)] with a ha hI
  intro t ht
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=actualPalmMarkedEnvCylinder ρ V g
  let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
  obtain ⟨η,hη⟩:=(ha t).2
  have hR:Tendsto (fun v:ℝ=>(F.1 (actualPalmMarkedJointRegularization a v.toNNReal)).re) (𝓝[<] t)
      (𝓝 (actualCylinderEval ρ s V g η).re):=by
    have H:= (Complex.continuous_re.comp (actualPalmCylinderEvalContinuous ρ s V g)).continuousAt.tendsto.comp hη
    change Tendsto (fun v:ℝ=>(actualCylinderEval ρ s V g (fun x=>actualPalmRightValue (actualPalmMarkedClampedEnv a) v x)).re) (𝓝[<] t) (𝓝 (actualCylinderEval ρ s V g η).re) at H
    apply H.congr'
    filter_upwards [(eventually_gt_nhds ht).filter_mono (nhdsWithin_le_nhds (s:=Iio t))] with v hv
    rw [actualPalmMarkedEnvCylinderEval]
    congr 1;congr 1;funext x
    change actualPalmRightValue _ v x=actualPalmRightValue _ ((v.toNNReal:NNReal):ℝ) x
    rw [Real.coe_toNNReal _ hv.le]
  have hG:Tendsto (fun v:ℝ=>actualPalmMarkedSupIntegrated G 0 v.toNNReal a) (𝓝[<] t)
      (𝓝 (actualPalmMarkedSupIntegrated G 0 t.toNNReal a)):=
    (((actualPalmMarkedSupIntegratedLipschitz G a).continuous.comp continuous_real_toNNReal).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨(actualCylinderEval ρ s V g η).re-(F.1 (actualPalmMarkedJointRegularization a 0)).re-actualPalmMarkedSupIntegrated G 0 t.toNNReal a,?_⟩
  have H: Tendsto (fun v:ℝ=>(F.1 (actualPalmMarkedJointRegularization a v.toNNReal)).re-(F.1 (actualPalmMarkedJointRegularization a 0)).re-
      actualPalmMarkedSupIntegrated G 0 v.toNNReal a) (𝓝[<] t)
      (𝓝 ((actualCylinderEval ρ s V g η).re-(F.1 (actualPalmMarkedJointRegularization a 0)).re-
      actualPalmMarkedSupIntegrated G 0 t.toNNReal a)):=(hR.sub tendsto_const_nhds).sub hG
  have he:∀v:ℝ,actualPalmMarkedEnvMartingale ρ p V g v.toNNReal a=
      (F.1 (actualPalmMarkedJointRegularization a v.toNNReal)).re-(F.1 (actualPalmMarkedJointRegularization a 0)).re-
      actualPalmMarkedSupIntegrated G 0 v.toNNReal a:=by
    intro v;unfold actualPalmMarkedEnvMartingale;dsimp only;rw [←hI]
  simpa only [he] using H

theorem actualPalmUniformLimitLeftLimit (F:ℕ→NNReal→ℝ) (M:NNReal→ℝ)
    (hA:∀T:NNReal,∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀t≤T,|F n t-M t|≤ε)
    (hL:∀(n:ℕ) (t:ℝ),0<t→∃L:ℝ,Tendsto (fun v:ℝ=>F n v.toNNReal) (𝓝[<] t) (𝓝 L)):
    ∀t:ℝ,0<t→∃L:ℝ,Tendsto (fun v:ℝ=>M v.toNNReal) (𝓝[<] t) (𝓝 L):=by
  intro t ht
  let T:=t.toNNReal
  have hL':∀n:ℕ,∃L:ℝ,Tendsto (fun v:ℝ=>F n v.toNNReal) (𝓝[<] t) (𝓝 L):=fun n=>hL n t ht
  choose l hl using hL'
  have hC:CauchySeq l:=by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,HN⟩:=hA T (ε/4) (by positivity)
    refine ⟨N,fun m hm n hn=>?_⟩
    have Hlim:Tendsto (fun v:ℝ=>|F m v.toNNReal-F n v.toNNReal|) (𝓝[<] t) (𝓝 |l m-l n|):=((hl m).sub (hl n)).abs
    have H:|l m-l n|≤ε/2:=by
      apply le_of_tendsto Hlim
      filter_upwards [self_mem_nhdsWithin] with v hv
      have hvT:v.toNNReal≤T:=Real.toNNReal_mono hv.le
      have H1:=HN m hm v.toNNReal hvT
      have H2:=HN n hn v.toNNReal hvT
      rw [abs_sub_comm] at H2
      have h:=abs_sub_le (F m v.toNNReal) (M v.toNNReal) (F n v.toNNReal)
      linarith
    rw [Real.dist_eq]
    linarith
  obtain ⟨L,hLm⟩:=cauchySeq_tendsto_of_complete hC
  refine ⟨L,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨N,HN⟩:=hA T (ε/4) (by positivity)
  obtain ⟨K,HK⟩:=eventually_atTop.mp (Metric.tendsto_nhds.mp hLm (ε/4) (by positivity))
  let n:=max N K
  have hnN:N≤n:=le_max_left _ _
  have hnK:K≤n:=le_max_right _ _
  have hLn:=HK n hnK
  filter_upwards [Metric.tendsto_nhds.mp (hl n) (ε/4) (by positivity),self_mem_nhdsWithin] with v hv hvt
  have hvtT:v.toNNReal≤T:=Real.toNNReal_mono hvt.le
  have HN':=HN n hnN v.toNNReal hvtT
  rw [Real.dist_eq] at hv hLn ⊢
  rw [abs_sub_comm] at HN'
  have h1:=abs_sub_le (M v.toNNReal) (F n v.toNNReal) L
  have h2:=abs_sub_le (F n v.toNNReal) (l n) L
  linarith

theorem actualPalmMarkedCompletedEnvCadlagAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r:ℕ→ℕ)
    (hA:∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      ∀T:NNReal,∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀t≤T,|actualPalmMarkedEnvMartingale ρ p (V (r n)) (g (r n)) t a-
        actualPalmMarkedCompletedEnvMartingale ρ p V g r t a|≤ε):
    ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      (∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>actualPalmMarkedCompletedEnvMartingale ρ p V g r v.toNNReal a) (𝓝[≥] t)
        (𝓝 (actualPalmMarkedCompletedEnvMartingale ρ p V g r t.toNNReal a)))∧
      (∀t:ℝ,0<t→∃L:ℝ,Tendsto (fun v:ℝ=>actualPalmMarkedCompletedEnvMartingale ρ p V g r v.toNNReal a) (𝓝[<] t) (𝓝 L)):=by
  have H:∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀n:ℕ,∀t:ℝ,0<t→∃L:ℝ,
      Tendsto (fun v:ℝ=>actualPalmMarkedEnvMartingale ρ p (V (r n)) (g (r n)) v.toNNReal a) (𝓝[<] t) (𝓝 L):=by
    rw [ae_all_iff];intro n
    exact actualPalmMarkedEnvMartingaleLeftLimitAE ρ hρ hρ1 p hp hpos (V (r n)) (g (r n))
  filter_upwards [hA,H,actualPalmMarkedCompletedEnvRightContinuousAE ρ hρ hρ1 p hp hpos V g r hA] with a ha hL hR
  exact ⟨hR,actualPalmUniformLimitLeftLimit _ _ ha hL⟩

#print axioms actualPalmMarkedEnvMartingaleLeftLimitAE
#print axioms actualPalmUniformLimitLeftLimit
#print axioms actualPalmMarkedCompletedEnvCadlagAE
end
end ASEPTwoPin
