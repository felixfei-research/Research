import ASEPActualPalmCommonGraphControl
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmCommonGraphEReferenceNorm (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (f:(actualPalmCylinderGraph ρ p).topologicalClosure):
    actualPalmCommonGraphE f.1.1=ENNReal.ofReal (‖actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy f‖^2):=by
  have h:=actualGlobalReferenceArrowGraphNormSq ρ hρ hρ1 p hp hpos hx hy f.1 f.2
  change ‖actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy f‖^2=(actualPalmCommonGraphE f.1.1).toReal at h
  rw [h]
  exact (ENNReal.ofReal_toReal (show actualPalmCommonGraphE f.1.1≠⊤ from (actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy f.1 f.2).1)).symm

theorem actualPalmUniformZDegreeBound (T q α ρ:ℝ) (hT:1≤T) (v:Fin 2→ℝ) (f:GlobalCloudL2)
    (μ:ℝ) (hμ:0<μ) (C:ℝ≥0∞)
    (hZ:let t:=fun n:ℕ=>T*((n:ℝ)+1)
      let w:=fun n:ℕ=>((n:ℝ)+1)^(-q)
      let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [t];linarith [show 0≤(n:ℝ) by positivity]
      (∑'k:ℕ,actualDegreeBallisticZ (k+1) (by omega) μ (t (k+1)) (w (k+1)) α ρ 8 hμ (ht (k+1)) v (actualCloudDegreeLpRestriction f (k+1)))≤C)
    (n:ℕ) (hn:0<n):
    actualDegreeBallisticZ n hn μ (T*((n:ℝ)+1)) (((n:ℝ)+1)^(-q)) α ρ 8 hμ
      (by apply one_le_mul_of_one_le_of_one_le hT;linarith [show 0≤(n:ℝ) by positivity]) v (actualCloudDegreeLpRestriction f n)≤C:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (ENNReal.le_tsum k).trans hZ

theorem actualPalmCommonGraphControlSequence (T q α ρ c γ C:ℝ)
    (hT:1≤T) (hq:0≤q) (hα:0<α) (hα1:α<1) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1) (hC:0<C)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (v:Fin 2→ℝ) (N:ℕ) (f:ℕ→(actualPalmCylinderGraph ρ p).topologicalClosure)
    (r:ActualGlobalReferenceArrowL2) (hr:Tendsto (fun i=>actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy (f i)) atTop (𝓝 r))
    (Zstar:ℝ≥0∞) (hZstar:Zstar≠⊤)
    (hZ:∀i (μ:ℝ)(hμ:0<μ),
      let t:=fun n:ℕ=>T*((n:ℝ)+1)
      let w:=fun n:ℕ=>((n:ℝ)+1)^(-q)
      let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [t];linarith [show 0≤(n:ℝ) by positivity]
      (∑'k:ℕ,actualDegreeBallisticZ (k+1) (by omega) μ (t (k+1)) (w (k+1)) α ρ 8 hμ (ht (k+1)) v (actualCloudDegreeLpRestriction (f i).1.1 (k+1)))≤Zstar):
    let X:=fun a:(actualPalmCylinderGraph ρ p).topologicalClosure=>√(actualPalmCommonGraphX ρ γ c C v N a.1.1).toReal
    let Y:=fun a:(actualPalmCylinderGraph ρ p).topologicalClosure=>√(actualPalmCommonGraphE a.1.1).toReal
    (∃B:ℝ,0≤B∧(∀j,X (f j)≤B)∧(∀j,Y (f j)≤B))∧
      (∀ε:ℝ,0<ε→∃m:ℕ,∀i≥m,∀j≥m,X (f i-f j)≤ε∧Y (f i-f j)≤ε):=by
  intro X Y
  let G:=actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy
  obtain ⟨A,H,hA,hH,h⟩:=actualPalmCommonGraphXQuantitative T q α ρ c γ C hT hα hα1 hc hγ hγ1 hC v N
  have hZ4:4*Zstar≠⊤:=ENNReal.mul_ne_top (by norm_num) hZstar
  have hZu (i:ℕ) (n:ℕ) (hn:0<n) (μ:ℝ) (hμ:0<μ):actualDegreeBallisticZ n hn μ
    (T*((n:ℝ)+1)) (((n:ℝ)+1)^(-q)) α ρ 8 hμ (by apply one_le_mul_of_one_le_of_one_le hT;linarith [show 0≤(n:ℝ) by positivity]) v (actualCloudDegreeLpRestriction (f i).1.1 n)≤Zstar:=
      actualPalmUniformZDegreeBound T q α ρ hT v (f i).1.1 μ hμ Zstar (hZ i μ hμ) n hn
  have hZd (i j:ℕ) (n:ℕ) (hn:0<n) (μ:ℝ) (hμ:0<μ):actualDegreeBallisticZ n hn μ
    (T*((n:ℝ)+1)) (((n:ℝ)+1)^(-q)) α ρ 8 hμ (by apply one_le_mul_of_one_le_of_one_le hT;linarith [show 0≤(n:ℝ) by positivity]) v (actualCloudDegreeLpRestriction (f i-f j).1.1 n)≤4*Zstar:=by
    change actualDegreeBallisticZ n hn μ _ _ α ρ 8 hμ _ v (actualCloudDegreeLpRestriction ((f i).1.1-(f j).1.1) n)≤_
    rw [actualBallisticDegreeRestrictionSub]
    apply (actualBallisticZSubBound n hn μ _ _ α ρ hμ _ hα.le v _ _ (actualCloudDegreeLpHomogeneous _ _) (actualCloudDegreeLpHomogeneous _ _)).trans
    exact (mul_le_mul_left' (add_le_add (hZu i n hn μ hμ) (hZu j n hn μ hμ)) 2).trans_eq (by ring)
  have hE (a:(actualPalmCylinderGraph ρ p).topologicalClosure):actualPalmCommonGraphE a.1.1=ENNReal.ofReal (‖G a‖^2):=
    actualPalmCommonGraphEReferenceNorm ρ hρ hρ1 p hp hpos hx hy a
  have hY (a:(actualPalmCylinderGraph ρ p).topologicalClosure):Y a=‖G a‖:=by
    unfold Y;rw [hE,ENNReal.toReal_ofReal (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  let b:=fun z:ℝ=>A*((1/4)*ENNReal.ofReal (z^2))^(1/2:ℝ)*(4*Zstar)^(1/2:ℝ)+H*ENNReal.ofReal (z^2)
  have hb (a:(actualPalmCylinderGraph ρ p).topologicalClosure) (hza:∀n hn μ hμ,actualDegreeBallisticZ n hn μ (T*((n:ℝ)+1)) (((n:ℝ)+1)^(-q)) α ρ 8 hμ
      (by apply one_le_mul_of_one_le_of_one_le hT;linarith [show 0≤(n:ℝ) by positivity]) v (actualCloudDegreeLpRestriction a.1.1 n)≤4*Zstar):
      actualPalmCommonGraphX ρ γ c C v N a.1.1≤b ‖G a‖:=by
    have hh:=h a.1.1 (by rw [hE];finiteness) (4*Zstar) hZ4 hza
    rw [hE] at hh
    exact hh
  have hbU:∀i,actualPalmCommonGraphX ρ γ c C v N (f i).1.1≤b ‖G (f i)‖:=fun i=>hb (f i) (fun n hn μ hμ=>(hZu i n hn μ hμ).trans (by simpa using mul_le_mul_right' (show (1:ℝ≥0∞)≤4 by norm_num) Zstar))
  have hbD:∀i j,actualPalmCommonGraphX ρ γ c C v N (f i-f j).1.1≤b ‖G (f i-f j)‖:=fun i j=>hb (f i-f j) (hZd i j)
  have hbfin(z:ℝ):b z≠⊤:=by unfold b;finiteness
  have hBmon:∀z w:ℝ,0≤z→z≤w→b z≤b w:=by intro z w hz hzw;unfold b;gcongr
  have hb0:Tendsto b (𝓝 0) (𝓝 0):=by
    have h0:Tendsto (fun z:ℝ=>ENNReal.ofReal (z^2)) (𝓝 0) (𝓝 0):=by
      simpa using ENNReal.tendsto_ofReal ((show Tendsto (fun x:ℝ=>x) (𝓝 0) (𝓝 0) from tendsto_id).pow 2)
    have h1:Tendsto (fun z:ℝ=>(1/4:ℝ≥0∞)*ENNReal.ofReal (z^2)) (𝓝 0) (𝓝 0):=by
      simpa only [mul_zero] using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr (by simp)) h0 (Or.inr (by norm_num))
    have h2:Tendsto (fun z:ℝ=>((1/4:ℝ≥0∞)*ENNReal.ofReal (z^2))^(1/2:ℝ)) (𝓝 0) (𝓝 0):=by
      simpa only [ENNReal.zero_rpow_of_pos (by norm_num:0<(1/2:ℝ))] using ((ENNReal.continuous_rpow_const (y:=(1/2:ℝ))).continuousAt.tendsto).comp h1
    have h3:Tendsto (fun z:ℝ=>A*((1/4:ℝ≥0∞)*ENNReal.ofReal (z^2))^(1/2:ℝ)) (𝓝 0) (𝓝 0):=by
      simpa only [mul_zero] using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr (by simp)) h2 (Or.inr hA)
    have h4:Tendsto (fun z:ℝ=>A*((1/4:ℝ≥0∞)*ENNReal.ofReal (z^2))^(1/2:ℝ)*(4*Zstar)^(1/2:ℝ)) (𝓝 0) (𝓝 0):=by
      simpa only [zero_mul] using ENNReal.Tendsto.mul h3 (Or.inr (by finiteness)) tendsto_const_nhds (Or.inr (by simp))
    have h5:Tendsto (fun z:ℝ=>H*ENNReal.ofReal (z^2)) (𝓝 0) (𝓝 0):=by
      simpa only [mul_zero] using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr (by simp)) h0 (Or.inr hH)
    simpa only [add_zero] using h4.add h5
  constructor
  · obtain ⟨m,hm⟩:=Metric.tendsto_atTop.mp hr 1 zero_lt_one
    let B:=1+‖r‖+∑i∈Finset.range m,‖G (f i)‖
    have hB:∀i,‖G (f i)‖≤B:=by
      intro i
      by_cases hi:i<m
      · exact (Finset.single_le_sum (f:=fun i=>‖G (f i)‖) (fun _ _=>norm_nonneg _) (Finset.mem_range.mpr hi)).trans (by unfold B; linarith [norm_nonneg r])
      · have hh:‖G (f i)-r‖<1:=hm i (le_of_not_gt hi)
        have h1:‖G (f i)‖≤‖G (f i)-r‖+‖r‖:=by simpa using norm_add_le (G (f i)-r) r
        unfold B;linarith [Finset.sum_nonneg (s:=Finset.range m) (fun k _=>norm_nonneg (G (f k)))]
    refine ⟨B+√(b B).toReal,by unfold B;positivity,fun i=>?_,fun i=>?_⟩
    · unfold X
      have h:=ENNReal.toReal_mono (hbfin B) ((hbU i).trans (hBmon _ _ (norm_nonneg _) (hB i)))
      have hbB : 0≤B := by unfold B; positivity
      exact (Real.sqrt_le_sqrt h).trans (by linarith)
    · rw [hY]
      exact (hB i).trans (by linarith [Real.sqrt_nonneg (b B).toReal])
  · intro ε hε
    have hε':0<ENNReal.ofReal (ε^2):=ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨δ,hδ,hbδ⟩:=Metric.mem_nhds_iff.mp (hb0 (Iio_mem_nhds hε'))
    let η:=min δ ε
    have hη:0<η:=lt_min hδ hε
    obtain ⟨m,hm⟩:=Metric.tendsto_atTop.mp hr (η/2) (by positivity)
    refine ⟨m,fun i hi j hj=>?_⟩
    have hi':‖G (f i)-r‖<η/2:=hm i hi
    have hj':‖G (f j)-r‖<η/2:=hm j hj
    have hdist:‖G (f i-f j)‖<η:=by rw [map_sub,show G (f i)-G (f j)=(G (f i)-r)-(G (f j)-r) by abel];linarith [norm_sub_le (G (f i)-r) (G (f j)-r)]
    have hδ':‖G (f i-f j)‖<δ:=hdist.trans_le (min_le_left _ _)
    have h:=ENNReal.toReal_mono ENNReal.ofReal_ne_top ((hbD i j).trans (hbδ (show ‖G (f i-f j)‖∈Metric.ball 0 δ from by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)];exact hδ')).le)
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at h
    refine ⟨(Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hε.le),?_⟩
    rw [hY];exact hdist.le.trans (min_le_right _ _)

#print axioms actualPalmCommonGraphEReferenceNorm
#print axioms actualPalmUniformZDegreeBound
#print axioms actualPalmCommonGraphControlSequence
end
end ASEPTwoPin
