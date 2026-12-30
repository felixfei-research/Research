import ASEPGenericProbabilityAbsoluteSquareBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000
theorem asepGenericScaledEndpointL1 {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (F G:NNReal→Ω→ℝ) (hF:∀t,MemLp (F t) 2 μ) (hG:∀t,MemLp (G t) 2 μ)
    (h0:∀ᵐz∂μ,F 0 z=G 0 z)
    (hL:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫z,(F T z-G T z)^2 ∂μ)) atTop (𝓝 0))
    (t:NNReal):
    Tendsto (fun n:ℕ=>∫z,|(n:ℝ)⁻¹*(F (((n^2:ℕ):NNReal)*t) z-G (((n^2:ℕ):NNReal)*t) z)| ∂μ) atTop (𝓝 0):=by
  by_cases ht:t=0
  · subst t
    have he:∀n:ℕ,(∫z,|(n:ℝ)⁻¹*(F (((n^2:ℕ):NNReal)*0) z-G (((n^2:ℕ):NNReal)*0) z)| ∂μ)=0:=by
      intro n
      rw [←integral_zero]
      apply integral_congr_ae
      filter_upwards [h0] with z hz
      simp [hz]
    simpa only [he] using (tendsto_const_nhds: Tendsto (fun _ :ℕ=>(0:ℝ)) atTop (𝓝 0))
  let N:=fun n:ℕ=>((n^2:ℕ):NNReal)*t
  have hN:Tendsto N atTop atTop:=by
    apply Tendsto.atTop_mul_const (show 0<t by exact pos_iff_ne_zero.mpr ht)
    apply tendsto_atTop_mono (f:=fun n:ℕ=>(n:NNReal)) _ tendsto_natCast_atTop_atTop
    intro n
    change (n:NNReal)≤((n^2:ℕ):NNReal)
    exact_mod_cast (show n≤n^2 by nlinarith)
  have hS:Tendsto (fun n:ℕ=>(t:ℝ)*((N n:ℝ)⁻¹*(∫z,(F (N n) z-G (N n) z)^2 ∂μ))) atTop (𝓝 0):=by
    simpa using (hL.comp hN).const_mul (t:ℝ)
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [(hS.eventually (eventually_lt_nhds (sq_pos_of_pos hε))),eventually_gt_atTop (0:ℕ)] with n hn hn0
  let δ:=fun z=>(n:ℝ)⁻¹*(F (N n) z-G (N n) z)
  have hδ:MemLp δ 2 μ:=((hF _).sub (hG _)).const_mul _
  have hSq:(∫z,(δ z)^2 ∂μ)=(t:ℝ)*((N n:ℝ)⁻¹*(∫z,(F (N n) z-G (N n) z)^2 ∂μ)):=by
    unfold δ
    simp_rw [mul_pow]
    rw [integral_const_mul]
    unfold N
    push_cast
    field_simp [(show (n:ℝ)≠0 by exact_mod_cast hn0.ne'),(show (t:ℝ)≠0 by exact_mod_cast ht)]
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
#print axioms asepGenericScaledEndpointL1
end
end ASEPTwoPin
