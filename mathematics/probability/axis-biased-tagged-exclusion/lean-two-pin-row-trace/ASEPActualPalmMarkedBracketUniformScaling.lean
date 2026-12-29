import ASEPActualPalmMarkedBracketFiniteGridScaling
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 7000000

theorem actualPalmBracketUniformScalingInProbability {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (B:NNReal→Ω→ℝ) (c:ℝ) (hc:0≤c)
    (hPath:∀ᵐa∂μ,B 0 a=0∧Monotone (fun t=>B t a))
    (hI:∀t,Integrable (B t) μ)
    (hL:Tendsto (fun T:ℝ=>∫a,|T⁻¹*B T.toNNReal a-c| ∂μ) atTop (𝓝 0))
    (S:NNReal) (ε:ℝ) (he:0<ε):
    Tendsto (fun T:ℝ=>μ {a|∃s:NNReal,s≤S∧ε < |T⁻¹*B (T*(s:ℝ)).toNNReal a-c*(s:ℝ)|}) atTop (𝓝 0):=by
  obtain ⟨N,hN⟩:=exists_nat_ge S
  obtain ⟨n,hn⟩:=exists_nat_gt (1+2*c/ε)
  have hn':0<n:=by
    have h:0≤2*c/ε:=div_nonneg (by positivity) he.le
    by_contra! hz
    have hz':n=0:=by omega
    simp [hz'] at hn
    linarith
  have hsmall:c/(n:ℝ)<ε/2:=by
    apply (div_lt_iff₀ (by exact_mod_cast hn')).mpr
    have H:= (div_lt_iff₀ he).mp (show 2*c/ε<(n:ℝ) by linarith)
    nlinarith
  let d:=ε/2
  have hd:0<d:=by positivity
  let q:=actualPalmMarkedClippedMeshTime S n
  let F:=fun (T:ℝ) (s:NNReal) a=>T⁻¹*B (T*(s:ℝ)).toNNReal a-c*(s:ℝ)
  let E:=fun (T:ℝ) (i:ℕ)=>{a|d≤|F T (q i) a|}
  have h0:∀ᵐa∂μ,B 0 a=0:=hPath.mono fun a ha=>ha.1
  have hMark (i:ℕ) (T:ℝ):μ (E T i)≤ENNReal.ofReal ((∫a,|F T (q i) a| ∂μ)/d):=by
    have hF:Integrable (fun a=>|F T (q i) a|) μ:=(((hI _).const_mul _).sub (integrable_const _)).abs
    have h:=mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun a=>abs_nonneg (F T (q i) a)) hF d
    change d*μ.real (E T i)≤_ at h
    have h' :=(le_div_iff₀ hd).mpr (show μ.real (E T i)*d≤_ by linarith)
    rw [←ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal h'
  have hLim (i:ℕ):Tendsto (fun T:ℝ=>ENNReal.ofReal ((∫a,|F T (q i) a| ∂μ)/d)) atTop (𝓝 0):=by
    have h:=ENNReal.tendsto_ofReal ((actualPalmBracketScaledTimeL1 μ B c h0 hL (q i)).div_const d)
    simpa [F] using h
  let I:=Finset.range (N*n+1)
  have hSum:Tendsto (fun T:ℝ=>∑i∈I,ENNReal.ofReal ((∫a,|F T (q i) a| ∂μ)/d)) atTop (𝓝 0):=by
    simpa using tendsto_finset_sum I (fun i _=>hLim i)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
  · exact Eventually.of_forall fun _=>zero_le _
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    calc
      _≤μ (⋃i∈I,E T i):=by
        apply measure_mono_ae
        filter_upwards [hPath] with a ha
        intro hBad
        by_contra! hGood
        have hGrid:∀i≤N*n,|F T (q i) a|≤d:=by
          intro i hi
          have hm:i∈I:=Finset.mem_range.mpr (by omega)
          have hnot:a∉E T i:=fun h=>hGood (Set.mem_iUnion₂.mpr ⟨i,hm,h⟩)
          exact (lt_of_not_ge hnot).le
        let f:=fun s:NNReal=>T⁻¹*B (T*(s:ℝ)).toNNReal a
        have hf:Monotone f:=by
          intro s t hst
          apply mul_le_mul_of_nonneg_left (ha.2 _) (inv_nonneg.mpr hT.le)
          exact Real.toNNReal_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast hst) hT.le)
        have hUni:=actualPalmMonotoneGridUniform f hf c hc S N n hN hn' d hd.le hGrid
        obtain ⟨s,hs,hBad⟩:=hBad
        have hBound:=hUni s hs
        change |F T s a|≤d+c/(n:ℝ) at hBound
        change ε < |F T s a| at hBad
        dsimp [d] at hBound
        linarith
      _≤∑i∈I,μ (E T i):=measure_biUnion_finset_le I (E T)
      _≤_:=Finset.sum_le_sum fun i _=>hMark i T

#print axioms actualPalmBracketUniformScalingInProbability
end
end ASEPTwoPin
