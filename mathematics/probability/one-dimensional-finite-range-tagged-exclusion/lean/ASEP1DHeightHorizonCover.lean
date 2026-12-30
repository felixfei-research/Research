import ASEP1DHeightScaleLimit
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem heightHorizonCover (T:NNReal) (hT:1<T) (m:ℕ) (hm:heightScaleHorizon m<T):
    ∃n:ℕ,m≤n∧T≤heightScaleHorizon n∧(n:ℝ)^12≤4096*Real.sqrt T:=by
  have hex:∃n:ℕ,T≤heightScaleHorizon n:=by
    obtain ⟨n,hn⟩:=exists_nat_gt (T:ℝ)
    refine ⟨max n 1,?_⟩
    apply NNReal.coe_le_coe.mp
    change (T:ℝ)≤((max n 1:ℕ):ℝ)^24
    have h1:(1:ℝ)≤(max n 1:ℕ):=by exact_mod_cast le_max_right n 1
    have h2:(n:ℝ)≤(max n 1:ℕ):=by exact_mod_cast le_max_left n 1
    exact (hn.le.trans h2).trans (by simpa using pow_le_pow_right₀ h1 (show 1≤24 by decide))
  let n:=Nat.find hex
  have hn:=Nat.find_spec hex
  have hn2:2≤n:=by
    by_contra H
    have hn1:n≤1:=by omega
    have H0:heightScaleHorizon n≤1:=by
      unfold heightScaleHorizon
      have H1:(n:NNReal)≤1:=by exact_mod_cast hn1
      exact (pow_le_pow_left₀ (zero_le _) H1 24).trans (by norm_num)
    exact (not_le_of_gt hT) (hn.trans H0)
  have hpre:heightScaleHorizon (n-1)<T:=lt_of_not_ge (Nat.find_min hex (show n-1<n by omega))
  have hm':m≤n:=by
    by_contra H
    have H0:heightScaleHorizon n≤heightScaleHorizon m:=by
      unfold heightScaleHorizon
      exact pow_le_pow_left₀ (zero_le _) (by exact_mod_cast (show n≤m by omega)) _
    exact (not_le_of_gt hm) (hn.trans H0)
  have h1:(n:ℝ)≤2*((n-1:ℕ):ℝ):=by
    exact_mod_cast (show n≤2*(n-1) by omega)
  have h2:((n-1:ℕ):ℝ)^24≤(T:ℝ):=by
    have H0:=NNReal.coe_le_coe.mpr hpre.le
    change ((↑(n-1:ℕ):NNReal):ℝ)^24≤(T:ℝ) at H0
    exact_mod_cast H0
  have h3:(n:ℝ)^24≤(4096*Real.sqrt T)^2:=by
    have H:=pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) n) h1 24
    rw [mul_pow] at H
    have H1:=mul_le_mul_of_nonneg_left h2 (show 0≤(2:ℝ)^24 by positivity)
    have Hr:=H.trans H1
    rw [mul_pow,Real.sq_sqrt (NNReal.coe_nonneg T)]
    norm_num at Hr ⊢
    exact Hr
  have h4:((n:ℝ)^12)^2≤(4096*Real.sqrt T)^2:=by convert h3 using 1 <;> ring
  exact ⟨n,hm',hn,(sq_le_sq₀ (by positivity) (by positivity)).mp h4⟩
#print axioms heightHorizonCover
end
end ASEP1D
