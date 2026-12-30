import ASEP1DHeightTargetScale
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2500000
theorem heightScaleTarget_window (n B:ℕ) (hn:1≤n) (v:ℝ) (hv:|v|≤B) (t:NNReal) (ht:t≤heightScaleHorizon n) (x:ℤ)
    (hx:|x-⌊v*t⌋|≤(n:ℤ)^18):|x|≤heightScaleRadius n B:=by
  have hn1:(1:ℝ)≤n:=by exact_mod_cast hn
  have h1:(1:ℝ)≤(n:ℝ)^24:=one_le_pow₀ hn1
  have hN:(n:ℝ)^18≤(n:ℝ)^24:=pow_le_pow_right₀ hn1 (by decide)
  have hT:(t:ℝ)≤(n:ℝ)^24:=by simpa [heightScaleHorizon] using NNReal.coe_le_coe.mpr ht
  have h:|v*(t:ℝ)|≤(B:ℝ)*(n:ℝ)^24:=by
    rw [abs_mul,abs_of_nonneg (NNReal.coe_nonneg _)]
    exact mul_le_mul hv hT (NNReal.coe_nonneg _) (Nat.cast_nonneg _)
  have H:=heightFloor_differenceBound (v*t) 0
  simp at H
  rw [abs_mul,abs_of_nonneg (NNReal.coe_nonneg _)] at h
  have hx':|((x:ℝ)-((⌊v*t⌋:ℤ):ℝ))|≤(n:ℝ)^18:=by exact_mod_cast hx
  have H2:=abs_add_le ((x:ℝ)-((⌊v*t⌋:ℤ):ℝ)) ((⌊v*t⌋:ℤ):ℝ)
  rw [sub_add_cancel] at H2
  have H3:|(x:ℝ)|≤((heightScaleRadius n B:ℤ):ℝ):=by
    unfold heightScaleRadius
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) B, mul_nonneg (Nat.cast_nonneg (α:=ℝ) B) (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 24)]
  exact_mod_cast H3
#print axioms heightScaleTarget_window
end
end ASEP1D
