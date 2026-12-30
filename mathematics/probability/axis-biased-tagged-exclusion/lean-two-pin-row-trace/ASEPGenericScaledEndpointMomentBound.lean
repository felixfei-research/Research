import ASEPGenericFiniteRVWeak
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000
theorem asepGenericScaledEndpointMomentBound {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (F:NNReal→Ω→ℝ) (h0:∀ᵐz∂μ,F 0 z=0)
    (c:ℝ) (hc:0≤c) (hM:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫z,(F T z)^2 ∂μ)) atTop (𝓝 c))
    (t:NNReal):
    ∀ᶠr:ℝ in atTop,(∫z,(r⁻¹*F ((r^2).toNNReal*t) z)^2 ∂μ)≤(t:ℝ)*(c+1):=by
  by_cases ht:t=0
  · subst t
    filter_upwards [] with r
    have H:(∫z,(r⁻¹*F ((r^2).toNNReal*0) z)^2 ∂μ)=0:=by
      rw [←integral_zero]
      apply integral_congr_ae
      filter_upwards [h0] with z hz;simp [hz]
    rw [H];simp
  let N:=fun r:ℝ=>(r^2).toNNReal*t
  have hN:Tendsto N atTop atTop:=by
    apply Tendsto.atTop_mul_const (show 0<t by exact pos_iff_ne_zero.mpr ht)
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (max 1 (b:ℝ))] with r hr
    have hr1:1≤r:=(le_max_left _ _).trans hr
    have hbr:(b:ℝ)≤r:=(le_max_right _ _).trans hr
    change b≤(r^2).toNNReal
    exact_mod_cast (show (b:ℝ)≤((r^2).toNNReal:ℝ) by rw [Real.coe_toNNReal _ (sq_nonneg r)]; nlinarith)
  filter_upwards [(hM.comp hN).eventually (eventually_lt_nhds (show c<c+1 by linarith)),eventually_gt_atTop (0:ℝ)] with r hr hr0
  change (∫z,(r⁻¹*F (N r) z)^2 ∂μ)≤_
  calc
    _=(t:ℝ)*((N r:ℝ)⁻¹*(∫z,(F (N r) z)^2 ∂μ)):=by
      simp_rw [mul_pow]
      rw [integral_const_mul]
      unfold N
      push_cast
      rw [Real.coe_toNNReal _ (sq_nonneg r)]
      field_simp [hr0.ne',(show (t:ℝ)≠0 by exact_mod_cast ht)]
    _≤_:=mul_le_mul_of_nonneg_left hr.le t.coe_nonneg
#print axioms asepGenericScaledEndpointMomentBound
end
end ASEPTwoPin
