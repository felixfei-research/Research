import ASEP1DHeightGridConstruction
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
def heightScaleHorizon (n:ℕ):NNReal:=(n:NNReal)^24
def heightScaleGrid (n B:ℕ):Finset ℝ:=heightRealGrid ((B:ℤ)*n) ((n:ℝ)^23)
def heightScaleRadius (n B:ℕ):ℤ:=(2*(B:ℤ)+2)*(n:ℤ)^24
theorem heightScaleGrid_card (n B:ℕ):
    (heightScaleGrid n B).card≤2*B*n+1:=by
  unfold heightScaleGrid
  apply (heightRealGrid_card _ (by positivity) _).trans
  have h:(0:ℤ)≤2*((B:ℤ)*n)+1:=by positivity
  have H:(2*((B:ℤ)*n)+1).toNat=2*B*n+1:=by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg h]
    push_cast
    ring
  rw [H]
theorem heightScaleGrid_cover (n B:ℕ) (hn:1≤n) (v c:ℝ) (hB:|v-c|≤B) (t:NNReal) (ht:t≤heightScaleHorizon n):
    ∃u∈heightScaleGrid n B,|(v-c)*t-u|+1≤(n:ℝ)^23+1:=by
  have hn0:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have h0:|((v-c)*(t:ℝ))|≤(((B:ℤ)*n:ℤ):ℝ)*(n:ℝ)^23:=by
    rw [abs_mul,abs_of_nonneg (NNReal.coe_nonneg _)]
    have hT:(t:ℝ)≤(n:ℝ)^24:=by simpa [heightScaleHorizon] using NNReal.coe_le_coe.mpr ht
    have H:=mul_le_mul hB hT (NNReal.coe_nonneg _) (Nat.cast_nonneg (α:=ℝ) B)
    push_cast
    convert H using 1 <;> ring
  obtain ⟨u,hu,Hu⟩:=heightRealGrid_cover ((B:ℤ)*n) (by positivity) ((n:ℝ)^23) (by positivity) ((v-c)*t) h0
  exact ⟨u,hu,add_le_add_right Hu _⟩
theorem heightScaleGrid_support (n B:ℕ) (hn:1≤n) (c:ℝ) (hc:|c|≤B) (u:ℝ) (hu:u∈heightScaleGrid n B) (k:ℤ)
    (hk:k∈heightAffineClipBox (n^18) u c (heightScaleHorizon n)):
    |k|≤heightScaleRadius n B:=by
  have hn1:(1:ℝ)≤n:=by exact_mod_cast hn
  have hN:(n:ℝ)^18≤(n:ℝ)^24:=pow_le_pow_right₀ hn1 (by decide)
  have h1:(1:ℝ)≤(n:ℝ)^24:=one_le_pow₀ hn1
  have hu':|u|≤(B:ℝ)*(n:ℝ)^24:=by
    have H:=heightRealGrid_bound ((B:ℤ)*n) (by positivity) ((n:ℝ)^23) (by positivity) u hu
    push_cast at H
    convert H using 1 <;> ring
  have hc':|c| *((heightScaleHorizon n:NNReal):ℝ)≤(B:ℝ)*(n:ℝ)^24:=by
    change |c| *((n:ℝ)^24)≤_
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have H:=heightAffineClipBox_coordinateBound (n^18) u c (heightScaleHorizon n) ((B:ℝ)*(n:ℝ)^24) hu' hc' k hk
  push_cast at H
  have hR:|(k:ℝ)|≤((heightScaleRadius n B:ℤ):ℝ):=by
    unfold heightScaleRadius
    push_cast
    linarith
  exact_mod_cast hR
theorem heightScaleTarget_support (n B:ℕ) (hn:1≤n) (v:ℝ) (hv:|v|≤B) (t:NNReal) (ht:t≤heightScaleHorizon n):
    |⌊v*t⌋|≤heightScaleRadius n B:=by
  have hn1:(1:ℝ)≤n:=by exact_mod_cast hn
  have h1:(1:ℝ)≤(n:ℝ)^24:=one_le_pow₀ hn1
  have hT:(t:ℝ)≤(n:ℝ)^24:=by simpa [heightScaleHorizon] using NNReal.coe_le_coe.mpr ht
  have h:|v*(t:ℝ)|≤(B:ℝ)*(n:ℝ)^24:=by
    rw [abs_mul,abs_of_nonneg (NNReal.coe_nonneg _)]
    exact mul_le_mul hv hT (NNReal.coe_nonneg _) (Nat.cast_nonneg _)
  have H:=heightFloor_differenceBound (v*t) 0
  simp at H
  have H1:|((⌊v*t⌋:ℤ):ℝ)|≤((heightScaleRadius n B:ℤ):ℝ):=by
    unfold heightScaleRadius
    push_cast
    rw [abs_mul,abs_of_nonneg (NNReal.coe_nonneg _)] at h
    nlinarith [Nat.cast_nonneg (α:=ℝ) B, mul_nonneg (Nat.cast_nonneg (α:=ℝ) B) (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 24)]
  exact_mod_cast H1
#print axioms heightScaleGrid_card
#print axioms heightScaleGrid_cover
#print axioms heightScaleGrid_support
#print axioms heightScaleTarget_support
end
end ASEP1D
