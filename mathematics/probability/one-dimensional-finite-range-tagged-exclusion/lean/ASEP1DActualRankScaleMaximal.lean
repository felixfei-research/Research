import ASEP1DGenericRankMartingaleMaximal
import ASEP1DActualRankFunctionalTerminalKVGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2500000
theorem actualRank_scaleMaximal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (hm:(∑z∈S,p z*(z:ℝ))≠0)
    (ε:ℝ) (he:0<ε):
    Tendsto (fun n:ℕ=>(pathLaw S ρ hρ hρ1 p hp)
      {a|∃t:NNReal,t≤heightScaleHorizon n∧ε*(n:ℝ)^18 < |(actualOrderRank S a t:ℝ)|}) atTop (𝓝 0):=by
  by_cases hdiv:∃a b:ℤ,a≠0∧b≠0∧b≠a∧b≠ -a∧labSignedPositive S p a∧labSignedPositive S p b
  · have hControl:=rankControlAll_exists S p hp hS hgen hdiv L (by omega) hZ 1 (by norm_num)
    obtain ⟨j,F,R,hR,hJ,N,Q,B,hN,hNL,hSq,hBI,hQ,hMean,hQ0,hCad,hBP,hE,hFunc⟩:=actualRankFunctionalBracketKV_general ρ hρ hρ1 S p hp 1 (by norm_num) hControl hS hsym L hL hZ hpos hm
    let μ:=pathLaw S ρ hρ hρ1 p hp
    let σ:=‖rankRawArrowVector ρ hρ hρ1 S p L hZ+j‖^2
    haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
    have hTime:Tendsto heightScaleHorizon atTop atTop:=by
      have H:Tendsto (fun n:ℕ=>(n:NNReal)) atTop atTop:=tendsto_natCast_atTop_atTop
      apply tendsto_atTop_mono' _ _ H
      filter_upwards [eventually_ge_atTop 1] with n hn
      unfold heightScaleHorizon
      have H1:(1:NNReal)≤n:=by exact_mod_cast hn
      simpa using pow_le_pow_right₀ H1 (show 1≤24 by decide)
    let A:=fun n:ℕ=>μ {a|∃t:NNReal,t≤heightScaleHorizon n∧ε*(n:ℝ)^18 < |(actualOrderRank S a t:ℝ)|}
    let D:=fun n:ℕ=>μ {a|∃t:NNReal,t≤heightScaleHorizon n∧(ε/2)*Real.sqrt (heightScaleHorizon n:ℝ)< |(actualOrderRank S a t:ℝ)-N t a|}
    let M:=fun n:ℕ=>ENNReal.ofReal (4*σ/ε^2/(n:ℝ)^12)
    have hD:Tendsto D atTop (𝓝 0):=(hFunc (ε/2) (by positivity)).comp hTime
    have hnat:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
    have hM:Tendsto M atTop (𝓝 0):=by
      have H:=((tendsto_inv_atTop_zero.comp hnat).pow 12).const_mul (4*σ/ε^2)
      have H1:Tendsto (fun n:ℕ=>4*σ/ε^2/(n:ℝ)^12) atTop (𝓝 (0:ℝ)):=by simpa [div_eq_mul_inv,inv_pow] using H
      simpa [M] using ENNReal.tendsto_ofReal H1
    have hlim:Tendsto (fun n=>D n+M n) atTop (𝓝 0):=by
      simpa using hD.add hM
    change Tendsto A atTop (𝓝 0)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · exact Eventually.of_forall fun _=>bot_le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
      have hn1:(1:ℝ)≤n:=by exact_mod_cast hn
      have hthr:(ε/2)*Real.sqrt (heightScaleHorizon n:ℝ)≤(ε/2)*(n:ℝ)^18:=by
        change (ε/2)*Real.sqrt ((n:ℝ)^24)≤_
        rw [show (n:ℝ)^24=((n:ℝ)^12)^2 by ring,Real.sqrt_sq (by positivity)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (by decide)) (by positivity)
      let E:= {a|∃t:NNReal,t≤heightScaleHorizon n∧(ε/2)*(n:ℝ)^18 < |N t a|}
      have hsub:{a|∃t:NNReal,t≤heightScaleHorizon n∧ε*(n:ℝ)^18 < |(actualOrderRank S a t:ℝ)|}⊆
        {a|∃t:NNReal,t≤heightScaleHorizon n∧(ε/2)*Real.sqrt (heightScaleHorizon n:ℝ)< |(actualOrderRank S a t:ℝ)-N t a|}∪E:=by
        rintro a ⟨t,ht,H⟩
        by_contra H0
        have h1:|(actualOrderRank S a t:ℝ)-N t a|≤(ε/2)*Real.sqrt (heightScaleHorizon n:ℝ):=le_of_not_gt fun h=>H0 (Or.inl ⟨t,ht,h⟩)
        have h2:|N t a|≤(ε/2)*(n:ℝ)^18:=le_of_not_gt fun h=>H0 (Or.inr ⟨t,ht,h⟩)
        have H1:=abs_add_le ((actualOrderRank S a t:ℝ)-N t a) (N t a)
        rw [sub_add_cancel] at H1
        linarith [h1.trans hthr]
      have hMax:=rankGenericMartingale_maximal _ μ N hN hNL (hCad.mono fun a ha=>ha.1) (heightScaleHorizon n) ((ε/2)*(n:ℝ)^18) (by positivity)
      rw [hE] at hMax
      have hEq:((heightScaleHorizon n:ℝ)*σ)/((ε/2)*(n:ℝ)^18)^2=4*σ/ε^2/(n:ℝ)^12:=by
        change (n:ℝ)^24*σ/((ε/2)*(n:ℝ)^18)^2=_
        field_simp [hn0.ne',he.ne'];ring
      rw [hEq] at hMax
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hMax))
  · have hNear:=generating_singleLength_nearest S p hS hgen hdiv
    have H:=nearest_rankZeroAllAE S hS ρ hρ hρ1 p hp hpos hNear
    have heq(n:ℕ):(pathLaw S ρ hρ hρ1 p hp)
      {a|∃t:NNReal,t≤heightScaleHorizon n∧ε*(n:ℝ)^18 < |(actualOrderRank S a t:ℝ)|}=0:=by
      rw [←measure_empty (μ:=pathLaw S ρ hρ hρ1 p hp)]
      apply measure_congr
      filter_upwards [H] with a ha
      apply propext
      change (∃t:NNReal,t≤heightScaleHorizon n∧ε*(n:ℝ)^18 < |(actualOrderRank S a t:ℝ)|)↔False
      rw [iff_false]
      rintro ⟨t,ht,h⟩
      rw [ha t,Int.cast_zero,abs_zero] at h
      exact (not_lt_of_ge (by positivity : 0≤ε*(n:ℝ)^18)) h
    simpa only [heq] using (tendsto_const_nhds (x:=(0:ENNReal)) (f:=(atTop:Filter ℕ)))
#print axioms actualRank_scaleMaximal
end
end ASEP1D
