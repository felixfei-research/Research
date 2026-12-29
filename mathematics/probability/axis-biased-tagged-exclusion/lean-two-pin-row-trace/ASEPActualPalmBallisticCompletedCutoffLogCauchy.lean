import ASEPActualPalmBallisticDriftLogGlobalZeroMass
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3200000

theorem actualBallisticDegreeRestrictionSub (f g:GlobalCloudL2) (n:ℕ):
    actualCloudDegreeLpRestriction (f-g) n=actualCloudDegreeLpRestriction f n-actualCloudDegreeLpRestriction g n:=by
  apply lp.ext;funext B
  rw [lp.coeFn_sub,Pi.sub_apply]
  change actualCloudDegreeRestriction (f-g:GlobalCloudL2) n B=actualCloudDegreeRestriction f n B-actualCloudDegreeRestriction g n B
  rw [lp.coeFn_sub]
  unfold actualCloudDegreeRestriction
  split_ifs <;> simp

theorem actualPalmCompletedCutoffLogCauchy (T q α ρ c γ:ℝ)
    (hT:1≤T) (hα:0<α) (hα1:α<1) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (f:ℕ→(actualPalmCylinderGraph ρ p).topologicalClosure)
    (r:ActualGlobalReferenceArrowL2)
    (hr:Tendsto (fun i=>actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy (f i)) atTop (𝓝 r))
    (C:ℝ≥0∞) (hC:C≠⊤)
    (hZ:∀i (μ:ℝ)(hμ:0<μ),
      let t:=fun n:ℕ=>T*((n:ℝ)+1)
      let w:=fun n:ℕ=>((n:ℝ)+1)^(-q)
      let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [t];linarith [show 0≤(n:ℝ) by positivity]
      (∑'k:ℕ,actualDegreeBallisticZ (k+1) (by omega) μ (t (k+1)) (w (k+1)) α ρ 8 hμ (ht (k+1)) (actualPalmTaggedVelocity p) (actualCloudDegreeLpRestriction (f i).1.1 (k+1)))≤C):
    ∀ ε:ℝ,0<ε→∃N:ℕ,∀i≥N,∀j≥N,
      (∑'k:ℕ,ENNReal.ofReal ((((k+1:ℕ):ℝ)+1)⁻¹^3)*actualDegreeDriftLogMass (k+1) ρ (actualPalmTaggedVelocity p)
        (actualCloudDegreeLpRestriction (f i-f j).1.1 (k+1)))≤ENNReal.ofReal ε:=by
  let G:=actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy
  let v:=actualPalmTaggedVelocity p
  let L:=∑'n:ℕ,ENNReal.ofReal (ballisticLowCoeff (1-α) c γ q (|ρ| *(∑j:Fin 2,|v j|)) T n)
  let H:=ENNReal.ofReal ((Real.pi^2/2)*(|ρ| *(∑j:Fin 2,|v j|))^2*(2+c)^2)
  have hL:L≠⊤:=ballisticLowCoeff_tsum _ _ _ _ _ _ (by linarith) hc hγ (by positivity) (by linarith)
  have hH:H≠⊤:=by unfold H;finiteness
  have hC':4*C≠⊤:=ENNReal.mul_ne_top (by norm_num) hC
  intro ε hε
  let b:=fun z:ℝ=> L*((1/4)*ENNReal.ofReal (z^2))^(1/2:ℝ)*(4*C)^(1/2:ℝ)+H*ENNReal.ofReal (z^2)
  have hb:Tendsto b (𝓝 0) (𝓝 0):=by
    have h0:Tendsto (fun z:ℝ=>ENNReal.ofReal (z^2)) (𝓝 0) (𝓝 0):=by
      simpa using ENNReal.tendsto_ofReal ((show Tendsto (fun x:ℝ=>x) (𝓝 0) (𝓝 0) from tendsto_id).pow 2)
    have h1:Tendsto (fun z:ℝ=>(1/4:ℝ≥0∞)*ENNReal.ofReal (z^2)) (𝓝 0) (𝓝 0):=by
      simpa only [mul_zero] using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr (by simp)) h0 (Or.inr (by norm_num))
    have h2:Tendsto (fun z:ℝ=>((1/4:ℝ≥0∞)*ENNReal.ofReal (z^2))^(1/2:ℝ)) (𝓝 0) (𝓝 0):=by
      simpa only [ENNReal.zero_rpow_of_pos (by norm_num:0<(1/2:ℝ))] using ((ENNReal.continuous_rpow_const (y:=(1/2:ℝ))).continuousAt.tendsto).comp h1
    have h3:Tendsto (fun z:ℝ=>L*((1/4:ℝ≥0∞)*ENNReal.ofReal (z^2))^(1/2:ℝ)) (𝓝 0) (𝓝 0):=by
      simpa only [mul_zero] using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr (by simp)) h2 (Or.inr hL)
    have h4:Tendsto (fun z:ℝ=>L*((1/4:ℝ≥0∞)*ENNReal.ofReal (z^2))^(1/2:ℝ)*(4*C)^(1/2:ℝ)) (𝓝 0) (𝓝 0):=by
      simpa only [zero_mul] using ENNReal.Tendsto.mul h3 (Or.inr (by finiteness)) tendsto_const_nhds (Or.inr (by simp))
    have h5:Tendsto (fun z:ℝ=>H*ENNReal.ofReal (z^2)) (𝓝 0) (𝓝 0):=by
      simpa only [mul_zero] using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr (by simp)) h0 (Or.inr hH)
    simpa only [add_zero] using h4.add h5
  have hε':0<ENNReal.ofReal ε:=ENNReal.ofReal_pos.mpr hε
  obtain ⟨δ,hδ,hbδ⟩:=Metric.mem_nhds_iff.mp (hb (Iio_mem_nhds hε'))
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hr (δ/2) (by positivity)
  refine ⟨N,fun i hi j hj=>?_⟩
  have hi':‖G (f i)-r‖<δ/2:=hN i hi
  have hj':‖G (f j)-r‖<δ/2:=hN j hj
  have hdist:‖G (f i-f j)‖<δ:=by
    rw [map_sub,show G (f i)-G (f j)=(G (f i)-r)-(G (f j)-r) by abel]
    linarith [norm_sub_le (G (f i)-r) (G (f j)-r)]
  let a:=fun n=>actualCloudDegreeLpRestriction (f i-f j).1.1 n
  let E:=∑'n,complexExchangeEnergy n (a n)
  have hE:E≠⊤:=by exact (actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy (f i-f j).1 (f i-f j).2).1
  have hEq:E=ENNReal.ofReal (‖G (f i-f j)‖^2):=by
    have h:=actualGlobalReferenceArrowGraphNormSq ρ hρ hρ1 p hp hpos hx hy (f i-f j).1 (f i-f j).2
    change ‖G (f i-f j)‖^2=(∑'n,complexExchangeEnergy n (actualCloudDegreeRestriction (f i-f j).1.1 n)).toReal at h
    rw [h]
    exact (ENNReal.ofReal_toReal hE).symm
  have hZb (n:ℕ) (hn:0<n) (μ:ℝ) (hμ:0<μ):actualDegreeBallisticZ n hn μ (T*((n:ℝ)+1)) (((n:ℝ)+1)^(-q)) α ρ 8 hμ (by apply one_le_mul_of_one_le_of_one_le hT;linarith [show 0≤(n:ℝ) by positivity]) v (a n)≤4*C:=by
    let t:=T*((n:ℝ)+1)
    let w:=((n:ℝ)+1)^(-q)
    have ht:1≤t:=by unfold t;apply one_le_mul_of_one_le_of_one_le hT;linarith [show 0≤(n:ℝ) by positivity]
    change actualDegreeBallisticZ n hn μ t w α ρ 8 hμ ht v (actualCloudDegreeLpRestriction ((f i).1.1-(f j).1.1) n)≤_
    rw [actualBallisticDegreeRestrictionSub]
    apply (actualBallisticZSubBound n hn μ t w α ρ hμ ht hα.le v _ _ (actualCloudDegreeLpHomogeneous _ _) (actualCloudDegreeLpHomogeneous _ _)).trans
    have hz(k:ℕ):actualDegreeBallisticZ n hn μ t w α ρ 8 hμ ht v (actualCloudDegreeLpRestriction (f k).1.1 n)≤C:=by
      have h:=hZ k μ hμ
      let Z:=fun m:ℕ=>actualDegreeBallisticZ (m+1) (by omega) μ (T*(((m+1:ℕ):ℝ)+1)) ((((m+1:ℕ):ℝ)+1)^(-q)) α ρ 8 hμ (by apply one_le_mul_of_one_le_of_one_le hT;linarith [show 0≤((m+1:ℕ):ℝ) by positivity]) v (actualCloudDegreeLpRestriction (f k).1.1 (m+1))
      have h':(∑'m,Z m)≤C:=h
      have hn':n-1+1=n:=by omega
      have hz:Z (n-1)≤C:=(ENNReal.le_tsum (f:=Z) (n-1)).trans h'
      unfold Z at hz
      simpa only [hn',t,w] using hz
    calc
      _≤2*(C+C):=mul_le_mul_left' (add_le_add (hz i) (hz j)) _
      _=_:=by ring
  have h:=actualBallisticDriftLogGlobalZeroMassBound T q α ρ c γ hT hα hα1 hc hγ hγ1 v a (fun n=>actualCloudDegreeLpHomogeneous _ n) hE (4*C) hC' hZb
  change _≤L*((1/4)*E)^(1/2:ℝ)*(4*C)^(1/2:ℝ)+H*E at h
  rw [hEq] at h
  apply h.trans
  exact (hbδ (show ‖G (f i-f j)‖∈Metric.ball 0 δ from by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)];exact hdist)).le

#print axioms actualBallisticDegreeRestrictionSub
#print axioms actualPalmCompletedCutoffLogCauchy
end
end ASEPTwoPin
