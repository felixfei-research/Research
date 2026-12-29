import ASEPActualPalmHomogeneousTestNonStrip
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3500000

theorem actualPalmCompletedGradeSeminormUniform (T q α ρ c γ:ℝ)
    (hT:1≤T) (hα:0<α) (hα1:α<1) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (f:ℕ→(actualPalmCylinderGraph ρ p).topologicalClosure)
    (r:ActualGlobalReferenceArrowL2) (hr:Tendsto (fun i=>actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy (f i)) atTop (𝓝 r))
    (Zstar:ℝ≥0∞) (hZstar:Zstar≠⊤)
    (hZ:∀i (μ:ℝ)(hμ:0<μ),
      let t:=fun n:ℕ=>T*((n:ℝ)+1)
      let w:=fun n:ℕ=>((n:ℝ)+1)^(-q)
      let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [t];linarith [show 0≤(n:ℝ) by positivity]
      (∑'k:ℕ,actualDegreeBallisticZ (k+1) (by omega) μ (t (k+1)) (w (k+1)) α ρ 8 hμ (ht (k+1)) (actualPalmTaggedVelocity p) (actualCloudDegreeLpRestriction (f i).1.1 (k+1)))≤Zstar)
    (n:ℕ) (hn:0<n):
    ∃B:ℝ≥0∞,B≠⊤∧∀j,actualPalmGradeSeminormSq ρ (actualPalmTaggedVelocity p) n (actualCloudDegreeLpRestriction (f j).1.1 n)≤B:=by
  let G:=actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy
  let v:=actualPalmTaggedVelocity p
  let u:=fun j=>actualCloudDegreeLpRestriction (f j).1.1 n
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hr 1 zero_lt_one
  let B:=1+‖r‖+∑j∈Finset.range N,‖G (f j)‖
  have hB:0≤B:=by unfold B;positivity
  have hBs:∀j,‖G (f j)‖≤B:=by
    intro j
    by_cases hj:N≤j
    · have h:=hN j hj
      rw [dist_eq_norm] at h
      have hh:‖G (f j)‖≤‖G (f j)-r‖+‖r‖:=by simpa using norm_add_le (G (f j)-r) r
      unfold B
      have hsum:(0:ℝ)≤∑j∈Finset.range N,‖G (f j)‖:=Finset.sum_nonneg (fun j _=>norm_nonneg _)
      linarith
    · have hh:‖G (f j)‖≤∑j∈Finset.range N,‖G (f j)‖:=Finset.single_le_sum (f:=fun j=>‖G (f j)‖) (fun j _=>norm_nonneg _) (Finset.mem_range.mpr (show j<N by omega))
      unfold B;linarith [norm_nonneg r]
  let E:=ENNReal.ofReal (B^2)
  have hE(j:ℕ):complexExchangeEnergy n (u j)≤E:=by
    have hh:=actualPalmGraphWholeReferenceEnergy ρ hρ hρ1 p hp hpos hx hy (f j)
    rw [actualGlobalReferenceExchangeEnergyRaw] at hh
    have he:(∑'n,complexExchangeEnergy n (f j).1.1)=ENNReal.ofReal (‖G (f j)‖^2):=hh
    have hR:complexExchangeEnergy n (u j)=complexExchangeEnergy n (f j).1.1:=actualCloudDegreeLpRestrictionEnergy _ _
    rw [hR]
    exact (ENNReal.le_tsum n).trans (he.le.trans (ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) hB).2 (hBs j))))
  let x:ℝ:=(n:ℝ)+1
  let L:=ENNReal.ofReal (ballisticLowCoeff (1-α) c γ q (|ρ| *(∑j:Fin 2,|v j|)) T n)
  let H:=ENNReal.ofReal ((Real.pi^2/2)*(|ρ| *(∑j:Fin 2,|v j|))^2*(2+c)^2)
  let K:=ENNReal.ofReal (x⁻¹^3)
  have hK:K≠0:=by unfold K x;exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  let M:=L*((1/4)*E)^(1/2:ℝ)*Zstar^(1/2:ℝ)+H*E
  have hMf:M≠⊤:=by unfold M L H E;finiteness
  refine ⟨E+M/K,by exact ENNReal.add_ne_top.mpr ⟨by unfold E;finiteness,ENNReal.div_ne_top hMf hK⟩,?_⟩
  intro j
  have HZ (μ:ℝ) (hμ:0<μ):actualDegreeBallisticZ n hn μ (T*x) (x^(-q)) α ρ 8 hμ
      (by unfold x;apply one_le_mul_of_one_le_of_one_le hT;linarith [show 0≤(n:ℝ) by positivity]) v (u j)≤Zstar:=by
    have h:=hZ j μ hμ
    let z:=fun k:ℕ=>actualDegreeBallisticZ (k+1) (by omega) μ (T*(((k+1:ℕ):ℝ)+1)) ((((k+1:ℕ):ℝ)+1)^(-q)) α ρ 8 hμ
      (by apply one_le_mul_of_one_le_of_one_le hT;linarith [show 0≤((k+1:ℕ):ℝ) by positivity]) v (actualCloudDegreeLpRestriction (f j).1.1 (k+1))
    have hh:(∑'k,z k)≤Zstar:=h
    have H':z (n-1)≤Zstar:=(ENNReal.le_tsum (f:=z) (n-1)).trans hh
    unfold z at H'
    simpa only [show n-1+1=n by omega,x,u] using H'
  have h:=actualBallisticDriftLogZeroMassBound n hn T q α ρ c γ hT hα hα1 hc hγ1 v (u j) (actualCloudDegreeLpHomogeneous _ _) Zstar hZstar HZ
  change K*actualDegreeDriftLogMass n ρ v (u j)≤L*((1/4)*complexExchangeEnergy n (u j))^(1/2:ℝ)*Zstar^(1/2:ℝ)+H*complexExchangeEnergy n (u j) at h
  have hD:actualDegreeDriftLogMass n ρ v (u j)≤M/K:=by
    apply (ENNReal.le_div_iff_mul_le (Or.inl hK) (Or.inl (by unfold K;finiteness))).2
    rw [mul_comm]
    apply h.trans
    unfold M
    gcongr <;> exact hE j
  exact add_le_add (hE j) hD

#print axioms actualPalmCompletedGradeSeminormUniform
end
end ASEPTwoPin
