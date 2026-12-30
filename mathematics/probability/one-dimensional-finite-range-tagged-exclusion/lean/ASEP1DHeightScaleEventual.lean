import ASEP1DHeightScaleMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem heightScaleEventual (S:Finset ℤ) (p:ℤ→ℝ) (ρ:ℝ) (K:ℤ) (hZ:∀z∈S,|z|≤K) (ε:ℝ) (he:0<ε):
    ∀ᶠ n:ℕ in atTop, 1≤n∧(∀z∈S,|z|≤((n^8:ℕ):ℤ))∧
      ε*(n:ℝ)^12/5/(2*((n:ℝ)^23+1))≤1∧
      ((heightScaleHorizon n:NNReal):ℝ)*heightAffineDriftBound S p ρ (n^18)≤(ε*(n:ℝ)^12/5)/3:=by
  let D:=2*((1+ρ)*heightKernelSecondMoment S p+|heightCharacteristic S ρ p|)
  have hreal:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hLarge:∀ᶠ n:ℕ in atTop, max ε (15*D/ε)≤(n:ℝ):=hreal.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop K.natAbs,hLarge] with n hn hK hL
  have hn1:(1:ℝ)≤n:=by exact_mod_cast hn
  have hn0:(0:ℝ)<n:=by linarith
  refine ⟨hn,?_,?_,?_⟩
  · intro z hz
    have h0:(K:ℤ)≤(K.natAbs:ℤ):=Int.le_natAbs
    exact (hZ z hz).trans (h0.trans (by exact_mod_cast hK.trans (Nat.le_pow (by decide:0<8))))
  · have hε:ε≤(n:ℝ):=(le_max_left _ _).trans hL
    apply (div_le_iff₀ (by positivity)).2
    have H:=mul_le_mul_of_nonneg_right hε (pow_nonneg hn0.le 12)
    have H1:(n:ℝ)*(n:ℝ)^12≤(n:ℝ)^23:=by rw [←pow_succ'];exact pow_le_pow_right₀ hn1 (by decide)
    nlinarith [H.trans H1,pow_nonneg hn0.le 23]
  · change (n:ℝ)^24*(D/((n^18:ℕ):ℝ))≤_
    push_cast
    rw [show (n:ℝ)^24*(D/(n:ℝ)^18)=D*(n:ℝ)^6 by field_simp [hn0.ne'] <;> ring]
    have hD:15*D/ε≤(n:ℝ):=(le_max_right _ _).trans hL
    have H:15*D≤ε*(n:ℝ):=by have h:=(div_le_iff₀ he).1 hD;linarith
    have H1:ε*(n:ℝ)≤ε*(n:ℝ)^6:=mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ hn1 (show 1≤6 by decide)) he.le
    have H2:=mul_le_mul_of_nonneg_right (H.trans H1) (pow_nonneg hn0.le 6)
    ring_nf at H2 ⊢
    linarith
#print axioms heightScaleEventual
end
end ASEP1D
