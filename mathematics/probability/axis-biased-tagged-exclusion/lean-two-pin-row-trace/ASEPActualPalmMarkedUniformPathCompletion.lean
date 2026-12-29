import ASEPActualPalmMarkedEnergyCauchyPathSubsequence
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def actualPalmPointwiseRealLimit {Ω:Type*} (F:ℕ→Ω→ℝ) (a:Ω):ℝ:=
  if CauchySeq (fun n=>F n a) then limUnder atTop (fun n=>F n a) else 0

theorem actualPalmPointwiseRealLimitTendsto {Ω:Type*} (F:ℕ→Ω→ℝ) (a:Ω)
    (h:CauchySeq (fun n=>F n a)):
    Tendsto (fun n=>F n a) atTop (𝓝 (actualPalmPointwiseRealLimit F a)):=by
  obtain ⟨x,hx⟩:=cauchySeq_tendsto_of_complete h
  unfold actualPalmPointwiseRealLimit
  rw [if_pos h,hx.limUnder_eq]
  exact hx

theorem actualPalmGeometricPathUniformCauchy (F:ℕ→NNReal→ℝ)
    (h:∀ᶠn:ℕ in atTop,∀t:NNReal,t≤(n+1:ℕ)→|F (n+1) t-F n t|≤(1/2:ℝ)^n):
    ∀T:NNReal,∃N:ℕ,∀m≥N,∀n≥N,∀t:NNReal,t≤T→
      |F m t-F n t|≤2*(1/2:ℝ)^(min m n):=by
  intro T
  obtain ⟨K,hK⟩:=eventually_atTop.mp h
  obtain ⟨L,hL⟩:=exists_nat_ge T
  refine ⟨max K L,?_⟩
  have hA:∀n≥max K L,∀m≥n,∀t≤T,|F m t-F n t|≤2*(1/2:ℝ)^n-2*(1/2:ℝ)^m:=by
    intro n hn m hm t ht
    induction m,hm using Nat.le_induction with
    | base=>simp
    | succ m hm ih=>
      have hmt:t≤(m+1:ℕ):=ht.trans (hL.trans (by exact_mod_cast (show L≤m+1 by omega)))
      have H:=hK m (by omega) t hmt
      calc
        _≤|F (m+1) t-F m t|+|F m t-F n t|:=abs_sub_le _ _ _
        _≤(1/2:ℝ)^m+(2*(1/2:ℝ)^n-2*(1/2:ℝ)^m):=add_le_add H ih
        _=_:=by rw [pow_succ];ring
  intro m hm n hn t ht
  rcases le_total m n with hmn|hnm
  · rw [min_eq_left hmn,abs_sub_comm]
    exact (hA m hm n hmn t ht).trans (sub_le_self _ (by positivity))
  · rw [min_eq_right hnm]
    exact (hA n hn m hnm t ht).trans (sub_le_self _ (by positivity))

theorem actualPalmGeometricPathLimitUniform (F:ℕ→NNReal→ℝ)
    (h:∀ᶠn:ℕ in atTop,∀t:NNReal,t≤(n+1:ℕ)→|F (n+1) t-F n t|≤(1/2:ℝ)^n):
    (∀t:NNReal,CauchySeq (fun n=>F n t))∧
    ∀T:NNReal,∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀t≤T,|F n t-actualPalmPointwiseRealLimit F t|≤ε:=by
  have h0:Tendsto (fun n:ℕ=>2*(1/2:ℝ)^n) atTop (𝓝 0):=by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num:(1/2:ℝ)<1)).const_mul 2
  have hC:∀t:NNReal,CauchySeq (fun n=>F n t):=by
    intro t
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,H⟩:=actualPalmGeometricPathUniformCauchy F h t
    obtain ⟨K,hK⟩:=eventually_atTop.mp (h0.eventually (eventually_lt_nhds hε))
    refine ⟨max N K,fun m hm n hn=>?_⟩
    rw [Real.dist_eq]
    exact (H m (by omega) n (by omega) t le_rfl).trans_lt (hK (min m n) (by omega))
  refine ⟨hC,?_⟩
  intro T ε hε
  obtain ⟨N,H⟩:=actualPalmGeometricPathUniformCauchy F h T
  obtain ⟨K,hK⟩:=eventually_atTop.mp (h0.eventually (eventually_lt_nhds hε))
  refine ⟨max N K,fun n hn t ht=>?_⟩
  have hlim:=actualPalmPointwiseRealLimitTendsto F t (hC t)
  have hL:Tendsto (fun m:ℕ=>|F n t-F m t|) atTop (𝓝 |F n t-actualPalmPointwiseRealLimit F t|):=(tendsto_const_nhds.sub hlim).abs
  apply le_of_tendsto hL
  filter_upwards [eventually_ge_atTop n] with m hm
  have H' :=H n (by omega) m (by omega) t ht
  rw [min_eq_left hm] at H'
  exact H'.trans (hK n (by omega)).le

theorem actualPalmMarkedEnergyCauchyUniformPathLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hReal:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (hC:∀ε:ℝ,0<ε→∃N:ℕ,∀m≥N,∀n≥N,actualPalmGraphEnergy
      ((actualPalmCylinderLp (V m) (g m) (hg m),actualPalmCylinderGeneratorLp ρ p (V m) (g m) (hg m))-
       (actualPalmCylinderLp (V n) (g n) (hg n),actualPalmCylinderGeneratorLp ρ p (V n) (g n) (hg n)))<ε):
    ∃r:ℕ→ℕ,StrictMono r∧
      ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
        let F:=fun n t=>actualPalmMarkedEnvMartingale ρ p (V (r n)) (g (r n)) t a
        (∀t:NNReal,CauchySeq (fun n=>F n t))∧
          ∀T:NNReal,∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀t≤T,|F n t-actualPalmPointwiseRealLimit F t|≤ε:=by
  obtain ⟨r,hr,H⟩:=actualPalmMarkedEnergyCauchyPathSubsequence ρ hρ hρ1 p hp hpos V g hg hReal hC
  refine ⟨r,hr,?_⟩
  filter_upwards [H] with a ha
  exact actualPalmGeometricPathLimitUniform _ ha

#print axioms actualPalmPointwiseRealLimitTendsto
#print axioms actualPalmGeometricPathUniformCauchy
#print axioms actualPalmGeometricPathLimitUniform
#print axioms actualPalmMarkedEnergyCauchyUniformPathLimit
end
end ASEPTwoPin
