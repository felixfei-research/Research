import ASEP1DAmbientEndpointMeanEstimate
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem diffusiveMeanBound_limit (a b:ℕ→ℝ) (C:ℝ) (hC:0≤C)
    (ha:Tendsto a atTop (𝓝 0)) (hb:Tendsto (fun n=>b n/(n:ℝ)) atTop (𝓝 0))
    (f:NNReal→ℝ) (hf:∀t,0≤f t)
    (h:∀t n,f t≤Real.sqrt (t:ℝ)*a n+(t:ℝ)*(C/((n:ℝ)+1))+2*b n):
    Tendsto (fun t:NNReal=>f t/Real.sqrt (t:ℝ)) atTop (𝓝 0):=by
  apply tendsto_order.2
  constructor
  · intro x hx
    exact Eventually.of_forall fun t=>hx.trans_le (div_nonneg (hf t) (Real.sqrt_nonneg _))
  · intro ε hε
    obtain ⟨K,hK⟩:=exists_nat_gt (8*C/ε+1)
    have hK0:0<K:=by
      have H:0≤8*C/ε:=by positivity
      by_contra! hn
      have :K=0:=by omega
      simp [this] at hK
      linarith
    have hKr:0<(K:ℝ):=by exact_mod_cast hK0
    have hKC:2*C/(K:ℝ)<ε/4:=by
      have H:8*C/ε<(K:ℝ):=by linarith
      have HH:8*C<(K:ℝ)*ε:=(div_lt_iff₀ hε).1 H
      apply (div_lt_iff₀ hKr).2
      linarith
    obtain ⟨N₁,hN₁⟩:=eventually_atTop.1 ((tendsto_order.1 ha).2 (ε/4) (by positivity))
    obtain ⟨N₂,hN₂⟩:=eventually_atTop.1 ((tendsto_order.1 hb).2 (ε/(8*(K:ℝ))) (by positivity))
    let M:=max 2 (max N₁ N₂)
    let R:NNReal:=(M:NNReal)^2
    filter_upwards [eventually_ge_atTop R] with t ht
    let s:=Real.sqrt (t:ℝ)
    have hs: (M:ℝ)≤s:=by
      apply (Real.le_sqrt (Nat.cast_nonneg _) (NNReal.coe_nonneg _)).2
      exact_mod_cast (show (M:NNReal)^2≤t from ht)
    have hs2:2≤s:=(show (2:ℝ)≤(M:ℝ) by exact_mod_cast le_max_left 2 (max N₁ N₂)).trans hs
    have hs0:0<s:=by linarith
    let m:=⌊s⌋₊
    have hm1:(M:ℝ)≤(m:ℝ):=by exact_mod_cast Nat.le_floor hs
    have hm2:(m:ℝ)≤s:=Nat.floor_le hs0.le
    have hm3:s<(m:ℝ)+1:=Nat.lt_floor_add_one _
    have hm0:0<m:=by
      have H:2≤M:=le_max_left _ _
      have H2:M≤m:=by exact_mod_cast hm1
      omega
    let n:=K*m
    have hn: m≤n:=by
      have H:1≤K:=by omega
      simpa [n] using Nat.mul_le_mul_right m H
    have hn0:0<(n:ℝ):=by exact_mod_cast hm0.trans_le hn
    have hn1:N₁≤n:=by
      have HM:N₁≤M:=(le_max_left _ _).trans (le_max_right _ _)
      exact HM.trans ((by exact_mod_cast hm1 : M≤m).trans hn)
    have hn2:N₂≤n:=by
      have HM:N₂≤M:=(le_max_right _ _).trans (le_max_right _ _)
      exact HM.trans ((by exact_mod_cast hm1 : M≤m).trans hn)
    have hsN:(n:ℝ)≤(K:ℝ)*s:=by
      dsimp [n];push_cast
      exact mul_le_mul_of_nonneg_left hm2 hKr.le
    have hsN2:(K:ℝ)*s≤2*((n:ℝ)+1):=by
      have hm: s≤2*(m:ℝ):=by linarith
      dsimp [n];push_cast
      nlinarith only [mul_le_mul_of_nonneg_left hm hKr.le]
    have hterm1:a n<ε/4:=hN₁ _ hn1
    have hterm2:s*(C/((n:ℝ)+1))≤2*C/(K:ℝ):=by
      apply (le_div_iff₀ hKr).2
      rw [mul_comm _ (K:ℝ),←mul_assoc,←mul_div_assoc]
      apply (div_le_iff₀ (by positivity:0<(n:ℝ)+1)).2
      calc
        (K:ℝ)*s*C≤2*((n:ℝ)+1)*C:=mul_le_mul_of_nonneg_right hsN2 hC
        _=_:=by ring
    have hterm3:2*b n<ε*s/4:=by
      have H: b n/(n:ℝ)<ε/(8*(K:ℝ)):=hN₂ _ hn2
      have H2: b n<ε/(8*(K:ℝ))*(n:ℝ):=(div_lt_iff₀ hn0).1 H
      have H3: ε/(8*(K:ℝ))*(n:ℝ)≤ε/(8*(K:ℝ))*((K:ℝ)*s):=mul_le_mul_of_nonneg_left hsN (by positivity)
      have H4:ε/(8*(K:ℝ))*((K:ℝ)*s)=ε*s/8:=by field_simp
      linarith
    have htS:(t:ℝ)=s^2:=(Real.sq_sqrt (NNReal.coe_nonneg t)).symm
    have H:=h t n
    change f t≤s*a n+(t:ℝ)*(C/((n:ℝ)+1))+2*b n at H
    rw [htS,pow_two,mul_assoc] at H
    change f t/s<ε
    apply (div_lt_iff₀ hs0).2
    have H1:=mul_lt_mul_of_pos_left hterm1 hs0
    have H2:=mul_lt_mul_of_pos_left (hterm2.trans_lt hKC) hs0
    nlinarith only [H,H1,H2,hterm3,mul_pos hε hs0]
#print axioms diffusiveMeanBound_limit
end
end ASEP1D
