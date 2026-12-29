import ASEPActualPalmMarkedTaggedKVFunctionalDisplacementComparison
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmTaggedProxyHorizonMonotone:Monotone actualPalmTaggedProxyHorizon:=by
  intro a b hab
  unfold actualPalmTaggedProxyHorizon
  exact_mod_cast (show (a+1)^10≤(b+1)^10 by gcongr)

theorem actualPalmTaggedProxyHorizonLargeCover (t:NNReal) (ht:1≤t):
    ∃n:ℕ,t≤actualPalmTaggedProxyHorizon n∧
      actualPalmCorrectorGridScale n≤32*Real.sqrt (t:ℝ)∧
      (∀m<n,actualPalmTaggedProxyHorizon m<t):=by
  have H:∃n:ℕ,t≤actualPalmTaggedProxyHorizon n:=by
    have h:∀ᶠn:ℕ in atTop,(t:ℝ)≤(actualPalmTaggedProxyHorizon n:ℝ):=tendsto_atTop.mp actualPalmTaggedProxyHorizonTendsto _
    obtain ⟨n,hn⟩:=h.exists
    exact ⟨n,by exact_mod_cast hn⟩
  let n:=Nat.find H
  have hn:t≤actualPalmTaggedProxyHorizon n:=Nat.find_spec H
  have hmin:∀m<n,actualPalmTaggedProxyHorizon m<t:=fun m hm=>lt_of_not_ge (Nat.find_min H hm)
  refine ⟨n,hn,?_,hmin⟩
  by_cases h0:n=0
  · rw [h0]
    have h:1≤Real.sqrt (t:ℝ):=by
      rw [←Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast ht)
    unfold actualPalmCorrectorGridScale
    norm_num
    linarith
  · have hn1:1≤n:=by omega
    have hp:=hmin (n-1) (by omega)
    have hp':((n:ℝ)^10)<(t:ℝ):=by
      have h:((actualPalmTaggedProxyHorizon (n-1):NNReal):ℝ)<(t:ℝ):=by exact_mod_cast hp
      have hnat:n-1+1=n:=by omega
      unfold actualPalmTaggedProxyHorizon at h
      rw [hnat] at h
      exact_mod_cast h
    have hS:(n:ℝ)^5≤Real.sqrt (t:ℝ):=by
      rw [←Real.sqrt_sq (by positivity:(0:ℝ)≤(n:ℝ)^5)]
      apply Real.sqrt_le_sqrt
      rw [←pow_mul]
      exact hp'.le
    have hN:(n:ℝ)+1≤2*(n:ℝ):=by
      have h:(1:ℝ)≤(n:ℝ):=by exact_mod_cast hn1
      linarith
    unfold actualPalmCorrectorGridScale
    calc
      _≤(2*(n:ℝ))^5:=pow_le_pow_left₀ (by positivity) hN _
      _=32*(n:ℝ)^5:=by ring
      _≤_:=mul_le_mul_of_nonneg_left hS (by norm_num)

theorem actualPalmTaggedProxyAllHorizonTransfer {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (X:NNReal→Ω→ℝ)
    (H:∀ε:ℝ,0<ε→Tendsto (fun n:ℕ=>μ {a|∃t:NNReal,t≤actualPalmTaggedProxyHorizon n∧
      ε*actualPalmCorrectorGridScale n < |X t a|}) atTop (𝓝 0)):
    ∀ε:ℝ,0<ε→Tendsto (fun T:NNReal=>μ {a|∃t:NNReal,t≤T∧ε*Real.sqrt (T:ℝ)< |X t a|}) atTop (𝓝 0):=by
  intro ε hε
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ζ hζ
  have HH:=ENNReal.tendsto_nhds_zero.mp (H (ε/32) (by positivity)) ζ hζ
  obtain ⟨N,hN⟩:=eventually_atTop.mp HH
  filter_upwards [eventually_ge_atTop (max 1 (actualPalmTaggedProxyHorizon N+1))] with T hT
  have h1:1≤T:=(le_max_left _ _).trans hT
  have hTN:actualPalmTaggedProxyHorizon N<T:=(lt_add_of_pos_right _ zero_lt_one).trans_le ((le_max_right _ _).trans hT)
  obtain ⟨n,hn,hS,hmin⟩:=actualPalmTaggedProxyHorizonLargeCover T h1
  have hNn:N≤n:=by
    by_contra! h
    have hh:=actualPalmTaggedProxyHorizonMonotone h.le
    exact (not_lt_of_ge (hn.trans hh)) hTN
  apply le_trans (b:=μ {a|∃t:NNReal,t≤actualPalmTaggedProxyHorizon n∧ε/32*actualPalmCorrectorGridScale n < |X t a|}) _ (hN n hNn)
  apply measure_mono
  rintro a ⟨t,ht,ha⟩
  exact ⟨t,ht.trans hn,(show ε/32*actualPalmCorrectorGridScale n≤ε*Real.sqrt (T:ℝ) by nlinarith only [mul_le_mul_of_nonneg_left hS hε.le]).trans_lt ha⟩

#print axioms actualPalmTaggedProxyHorizonMonotone
#print axioms actualPalmTaggedProxyHorizonLargeCover
#print axioms actualPalmTaggedProxyAllHorizonTransfer
end
end ASEPTwoPin
