import ASEP1DLabFieldMartingaleEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem labFieldTotal_rightLocallyConstant (S D:Finset ℤ) (q:ℤ→ℤ→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))
    (hf:∀t:NNReal,(labFieldJumpTimes S D a t).Finite) (t:NNReal):
    ∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→labFieldJumpTotal S D q a 0 v=labFieldJumpTotal S D q a 0 t:=by
  let T:=t+1
  let J:=(hf T).toFinset
  let U:=J.filter (fun v=>t<v)
  have hT:t<T:=lt_add_of_pos_right t zero_lt_one
  have H(r:NNReal)(hr:t<r)(hrT:r≤T)(hno : ∀ u ∈ J, t < u → r ≤ u):
      ∀v:NNReal,t≤v→v<r→labFieldJumpTotal S D q a 0 v=labFieldJumpTotal S D q a 0 t:=by
    intro v htv hvr
    rw [labFieldTotal_intervalSum S D q a 0 v T (hvr.le.trans hrT) (hf v) (hf T),
        labFieldTotal_intervalSum S D q a 0 t T (hT.le) (hf t) (hf T)]
    apply Finset.sum_congr rfl
    intro u hu
    by_cases hx:u≤t
    · have hx':u≤v:=hx.trans htv
      simp [hx,hx']
    · have htu:t<u:=lt_of_not_ge hx
      have hru:=hno u hu htu
      have hvu:¬u≤v:=not_le.mpr (hvr.trans_le hru)
      simp [hx,hvu]
  by_cases h:U.Nonempty
  · let r:=min T (U.min' h)
    have hmin:U.min' h∈U:=Finset.min'_mem U h
    have hr:t<r:=lt_min hT (Finset.mem_filter.mp hmin).2
    refine ⟨r,hr,H r hr (min_le_left _ _) ?_⟩
    intro u hu htu
    exact (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hu,htu⟩))
  · refine ⟨T,hT,H T hT le_rfl ?_⟩
    intro u hu htu
    exact False.elim (h ⟨u,Finset.mem_filter.mpr ⟨hu,htu⟩⟩)
theorem labFieldDrift_timeLipschitz (S D:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0)
    (C:ℝ) (hC:0≤C) (hBq:∀u z,|q u z|≤C) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    LipschitzWith ⟨labFieldRateBound S D p C,labFieldRateBound_nonneg S D p hp C hC⟩ (fun t:NNReal=>∫v in (0:ℝ)..(t:ℝ),labFieldRate S D p q (actualLabOccupation S a v.toNNReal)):=by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [dist_eq_norm,Real.norm_eq_abs,NNReal.dist_eq]
  let f:=fun v:ℝ=>labFieldRate S D p q (actualLabOccupation S a v.toNNReal)
  have hF(r u:NNReal):IntervalIntegrable f volume (r:ℝ) (u:ℝ):=labActualInterval_integrable S (labFieldRate S D p q) (labFieldRate_measurable S D p q) (labFieldRateBound S D p C) (labFieldRate_bound S D D p hp q hq C hC hBq) a r u
  have H:=intervalIntegral.integral_add_adjacent_intervals (hF 0 t) (hF t s)
  simp only [NNReal.coe_zero] at H
  change |(∫v in (0:ℝ)..(s:ℝ),f v)-(∫v in (0:ℝ)..(t:ℝ),f v)|≤_
  rw [show (∫v in (0:ℝ)..(s:ℝ),f v)-(∫v in (0:ℝ)..(t:ℝ),f v)=(∫v in (t:ℝ)..(s:ℝ),f v) by linarith only [H],←Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun v _=>by rw [Real.norm_eq_abs];exact labFieldRate_bound S D D p hp q hq C hC hBq _)
theorem labFieldMartingale_rightAE (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0) (C:ℝ) (hC:0≤C) (hBq:∀u z,|q u z|≤C):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>labFieldMartingale S D p q v.toNNReal a) (𝓝[≥] t) (𝓝 (labFieldMartingale S D p q t.toNNReal a)):=by
  filter_upwards [labFieldJumpTimes_finiteAE S hS ρ hρ hρ1 p hp,labFieldMartingale_exactAE S D hS ρ hρ hρ1 p hp q hq C hC hBq] with a hf hm
  let I:=fun t:ℝ=>∫v in (0:ℝ)..(t.toNNReal:ℝ),labFieldRate S D p q (actualLabOccupation S a v.toNNReal)
  let X:=fun t:ℝ=>labFieldJumpTotal S D q a 0 t.toNNReal
  have hI:Continuous I:=(labFieldDrift_timeLipschitz S D p hp q hq C hC hBq a).continuous.comp continuous_real_toNNReal
  have he:∀t:ℝ,labFieldMartingale S D p q t.toNNReal a=X t-I t:=fun t=>hm _
  intro t ht
  obtain ⟨r,hr,hR⟩:=labFieldTotal_rightLocallyConstant S D q a (hf D) t.toNNReal
  have hrt:t<(r:ℝ):=by rw [←Real.coe_toNNReal t ht];exact_mod_cast hr
  have hX:Tendsto X (𝓝[≥] t) (𝓝 (X t)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hrt).filter_mono nhdsWithin_le_nhds] with v hv hvr
    change t≤v at hv
    have hvr':v.toNNReal<r:=by
      exact_mod_cast (show (v.toNNReal:ℝ)<(r:ℝ) by rw [Real.coe_toNNReal v (ht.trans hv)];exact hvr)
    have hvt:t.toNNReal≤v.toNNReal:=Real.toNNReal_le_toNNReal hv
    unfold X
    rw [hR v.toNNReal hvt hvr']
  simpa only [he] using hX.sub (hI.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
#print axioms labFieldTotal_rightLocallyConstant
#print axioms labFieldDrift_timeLipschitz
#print axioms labFieldMartingale_rightAE
end
end ASEP1D
