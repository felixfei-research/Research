import ASEPGenericProbabilityAbsoluteSquareBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000
theorem asepGenericRealScaledEndpointL1 {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (F G:NNReal→Ω→ℝ) (hF:∀t,MemLp (F t) 2 μ) (hG:∀t,MemLp (G t) 2 μ)
    (h0:∀ᵐz∂μ,F 0 z=G 0 z)
    (hL:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫z,(F T z-G T z)^2 ∂μ)) atTop (𝓝 0))
    (t:NNReal):
    Tendsto (fun n:ℝ=>∫z,|n⁻¹*(F ((n^2).toNNReal*t) z-G ((n^2).toNNReal*t) z)| ∂μ) atTop (𝓝 0):=by
  by_cases ht:t=0
  · subst t
    have he:∀n:ℝ,(∫z,|n⁻¹*(F ((n^2).toNNReal*0) z-G ((n^2).toNNReal*0) z)| ∂μ)=0:=by
      intro n
      rw [←integral_zero]
      apply integral_congr_ae
      filter_upwards [h0] with z hz
      simp [hz]
    simpa only [he] using (tendsto_const_nhds: Tendsto (fun _ :ℝ=>(0:ℝ)) atTop (𝓝 0))
  let N:=fun n:ℝ=>(n^2).toNNReal*t
  have hN:Tendsto N atTop atTop:=by
    apply Tendsto.atTop_mul_const (show 0<t by exact pos_iff_ne_zero.mpr ht)
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (max 1 (b:ℝ))] with r hr
    have hr1:1≤r:=(le_max_left _ _).trans hr
    have hbr:(b:ℝ)≤r:=(le_max_right _ _).trans hr
    change b≤(r^2).toNNReal
    exact_mod_cast (show (b:ℝ)≤((r^2).toNNReal:ℝ) by rw [Real.coe_toNNReal _ (sq_nonneg r)]; nlinarith)
  have hS:Tendsto (fun n:ℝ=>(t:ℝ)*((N n:ℝ)⁻¹*(∫z,(F (N n) z-G (N n) z)^2 ∂μ))) atTop (𝓝 0):=by
    simpa using (hL.comp hN).const_mul (t:ℝ)
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [(hS.eventually (eventually_lt_nhds (sq_pos_of_pos hε))),eventually_gt_atTop (0:ℝ)] with n hn hn0
  let δ:=fun z=>n⁻¹*(F (N n) z-G (N n) z)
  have hδ:MemLp δ 2 μ:=((hF _).sub (hG _)).const_mul _
  have hSq:(∫z,(δ z)^2 ∂μ)=(t:ℝ)*((N n:ℝ)⁻¹*(∫z,(F (N n) z-G (N n) z)^2 ∂μ)):=by
    unfold δ
    simp_rw [mul_pow]
    rw [integral_const_mul]
    unfold N
    push_cast
    rw [Real.coe_toNNReal _ (sq_nonneg n)]
    field_simp [hn0.ne',(show (t:ℝ)≠0 by exact_mod_cast ht)]
  have hA:=asepGenericProbabilityAbsoluteSquareBound μ δ hδ ε hε (hSq.trans_le hn.le)
  have hB:=asepGenericProbabilityAbsoluteSquareBound μ δ hδ (Real.sqrt (∫z,(δ z)^2 ∂μ)+ε/2) (by positivity) (by nlinarith [Real.sq_sqrt (show 0≤∫z,(δ z)^2 ∂μ by positivity),Real.sqrt_nonneg (∫z,(δ z)^2 ∂μ)])
  change dist (∫z,|δ z| ∂μ) 0<ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _=>abs_nonneg _)]
  let e:= (Real.sqrt (∫z,(δ z)^2 ∂μ)+ε)/2
  have hs:Real.sqrt (∫z,(δ z)^2 ∂μ)<ε:=by
    apply (Real.sqrt_lt' hε).2
    exact hSq.trans_lt hn
  have he:0<e:=by unfold e;positivity
  have hq:(∫z,(δ z)^2 ∂μ)≤e^2:=by
    have hsq:=Real.sq_sqrt (show 0≤∫z,(δ z)^2 ∂μ by positivity)
    unfold e
    nlinarith [Real.sqrt_nonneg (∫z,(δ z)^2 ∂μ)]
  exact (asepGenericProbabilityAbsoluteSquareBound μ δ hδ e he hq).trans_lt (by unfold e;linarith)
#print axioms asepGenericRealScaledEndpointL1
end
end ASEPTwoPin
