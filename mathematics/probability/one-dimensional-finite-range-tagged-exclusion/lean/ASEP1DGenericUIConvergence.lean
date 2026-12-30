import ASEP1DGenericApproxUI
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem diffusiveUI_normConvergence {Ω ι:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (l:Filter ι) (X:ι→Lp ℝ 2 μ)
    (hClip:Tendsto (fun t=>∫a,min 1 |X t a|∂μ) l (𝓝 0))
    (hApprox:∀ε:ℝ,0<ε→∃Y:ι→Lp ℝ 2 μ,∃C:ℝ,0≤C∧
      ∀ᶠt in l,‖X t-Y t‖≤ε∧Integrable (fun a=>Y t a^4) μ∧(∫a,Y t a^4∂μ)≤C):
    Tendsto (fun t=>‖X t‖) l (𝓝 0):=by
  apply tendsto_order.2
  constructor
  · intro a ha;exact Eventually.of_forall (fun t=>ha.trans_le (norm_nonneg _))
  · intro a ha
    let ε:=a/4
    have hε:0<ε:=by unfold ε;positivity
    obtain ⟨Y,C,hC,hY⟩:=hApprox ε hε
    let K:=Real.sqrt (8*C/a^2+1)
    have hK:0<K:=Real.sqrt_pos.2 (by positivity)
    have hKs:K^2=8*C/a^2+1:=Real.sq_sqrt (by positivity)
    have hCK:2*C/K^2≤a^2/4:=by
      apply (div_le_iff₀ (sq_pos_of_pos hK)).2
      rw [hKs,mul_add]
      have hE:a^2/4*(8*C/a^2)=2*C:=by field_simp;ring
      rw [hE]
      linarith [sq_nonneg a]
    let A:=1+2*K^2
    have hA:0<A:=by unfold A;positivity
    have hC0:Tendsto (fun t=>A*(∫a,min 1 |X t a|∂μ)) l (𝓝 0):=by
      simpa using (tendsto_const_nhds (x:=A)).mul hClip
    have hSmall:= (tendsto_order.1 hC0).2 (a^2/4) (by positivity)
    filter_upwards [hY,hSmall] with t ht hs
    have H:=diffusiveUI_integral μ (X t) (Y t) K hK ht.2.1
    have h1:2*‖X t-Y t‖^2≤2*ε^2:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht.1 2) (by norm_num)
    have h2:2*(∫a,Y t a^4∂μ)/K^2≤2*C/K^2:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2.2 (by norm_num)) (sq_nonneg K)
    have h3:‖X t‖^2<a^2:=by
      change A*(∫a,min 1 |X t a|∂μ)<a^2/4 at hs
      change ‖X t‖^2≤2*‖X t-Y t‖^2+2*(∫a,Y t a^4∂μ)/K^2+A*(∫a,min 1 |X t a|∂μ) at H
      unfold ε at h1
      nlinarith only [H,h1,h2,hCK,hs,sq_pos_of_pos ha]
    exact (sq_lt_sq₀ (norm_nonneg _) ha.le).mp h3
#print axioms diffusiveUI_normConvergence
end
end ASEP1D
