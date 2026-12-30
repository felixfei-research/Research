import ASEP1DWeakRankEndpointTruncatedBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem rankTruncatedDiffusive_limit (a f:NNReal→ℝ) (b:ℕ→ℝ) (C:ℝ) (hC:0≤C)
    (ha:Tendsto (fun t=>a t/Real.sqrt (t:ℝ)) atTop (𝓝 0))
    (hb:Tendsto (fun n=>b n/(n:ℝ)) atTop (𝓝 0))
    (hf:∀t,0≤f t)
    (h:∀t:NNReal,0<t→∀n:ℕ,0<n→f t≤(a t+b n)/Real.sqrt (t:ℝ)+C*(t:ℝ)/(n:ℝ)^2):
    Tendsto f atTop (𝓝 0):=by
  apply tendsto_order.2
  constructor
  · intro x hx;exact Eventually.of_forall fun t=>hx.trans_le (hf t)
  · intro ε hε
    obtain ⟨K,hK⟩:=exists_nat_gt (12*C/ε+1)
    have hK0:0<K:=by
      have H:0≤12*C/ε:=by positivity
      by_contra! hn
      have :K=0:=by omega
      simp [this] at hK
      linarith
    have hKr:0<(K:ℝ):=by exact_mod_cast hK0
    have hKC:4*C/(K:ℝ)^2<ε/3:=by
      have H:12*C/ε<(K:ℝ):=by linarith
      have HH:12*C<(K:ℝ)*ε:=(div_lt_iff₀ hε).1 H
      have hK1:1≤(K:ℝ):=by exact_mod_cast hK0
      have H2:(K:ℝ)*ε≤(K:ℝ)^2*ε:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hK1) (mul_nonneg hKr.le hε.le)]
      apply (div_lt_iff₀ (by positivity:0<(K:ℝ)^2)).2
      linarith
    obtain ⟨N,hN⟩:=eventually_atTop.1 ((tendsto_order.1 hb).2 (ε/(3*(K:ℝ))) (by positivity))
    let M:=max 2 N
    let R:NNReal:=(M:NNReal)^2
    filter_upwards [eventually_ge_atTop R,(tendsto_order.1 ha).2 (ε/3) (by positivity)] with t ht hA
    let s:=Real.sqrt (t:ℝ)
    have hs:(M:ℝ)≤s:=by
      apply (Real.le_sqrt (Nat.cast_nonneg _) (NNReal.coe_nonneg _)).2
      exact_mod_cast (show (M:NNReal)^2≤t from ht)
    have hs2:2≤s:=(show (2:ℝ)≤(M:ℝ) by exact_mod_cast le_max_left 2 N).trans hs
    have hs0:0<s:=by linarith
    have ht0:0<t:=by
      have H:(t:ℝ)=s^2:=(Real.sq_sqrt (NNReal.coe_nonneg t)).symm
      exact_mod_cast (show 0<(t:ℝ) by rw [H];positivity)
    let m:=⌊s⌋₊
    have hm1:(M:ℝ)≤(m:ℝ):=by exact_mod_cast Nat.le_floor hs
    have hm2:(m:ℝ)≤s:=Nat.floor_le hs0.le
    have hm3:s<(m:ℝ)+1:=Nat.lt_floor_add_one _
    have hm0:0<m:=by
      have H:2≤M:=le_max_left _ _
      have H2:M≤m:=by exact_mod_cast hm1
      omega
    let n:=K*m
    have hn:m≤n:=by
      have H:1≤K:=by omega
      simpa [n] using Nat.mul_le_mul_right m H
    have hn0:0<n:=hm0.trans_le hn
    have hnr:0<(n:ℝ):=by exact_mod_cast hn0
    have hnN:N≤n:=(le_max_right _ _).trans ((by exact_mod_cast hm1 : M≤m).trans hn)
    have hsN:(n:ℝ)≤(K:ℝ)*s:=by
      dsimp [n];push_cast
      exact mul_le_mul_of_nonneg_left hm2 hKr.le
    have hsN2:(K:ℝ)*s≤2*(n:ℝ):=by
      have hm:s≤2*(m:ℝ):=by linarith
      dsimp [n];push_cast
      nlinarith only [mul_le_mul_of_nonneg_left hm hKr.le]
    have htermB:b n/s<ε/3:=by
      have H: b n/(n:ℝ)<ε/(3*(K:ℝ)):=hN _ hnN
      have H2:b n<ε/(3*(K:ℝ))*(n:ℝ):=(div_lt_iff₀ hnr).1 H
      have H3:ε/(3*(K:ℝ))*(n:ℝ)≤ε/(3*(K:ℝ))*((K:ℝ)*s):=mul_le_mul_of_nonneg_left hsN (by positivity)
      have H4:ε/(3*(K:ℝ))*((K:ℝ)*s)=ε*s/3:=by field_simp
      apply (div_lt_iff₀ hs0).2
      linarith
    have htermR:C*(t:ℝ)/(n:ℝ)^2≤4*C/(K:ℝ)^2:=by
      have H:((K:ℝ)*s)^2≤(2*(n:ℝ))^2:=pow_le_pow_left₀ (by positivity) hsN2 2
      have htS:(t:ℝ)=s^2:=(Real.sq_sqrt (NNReal.coe_nonneg t)).symm
      rw [htS]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [mul_le_mul_of_nonneg_left H hC]
    have H:=h t ht0 n hn0
    change f t≤(a t+b n)/s+C*(t:ℝ)/(n:ℝ)^2 at H
    rw [add_div] at H
    change a t/s<ε/3 at hA
    linarith
#print axioms rankTruncatedDiffusive_limit
end
end ASEP1D
