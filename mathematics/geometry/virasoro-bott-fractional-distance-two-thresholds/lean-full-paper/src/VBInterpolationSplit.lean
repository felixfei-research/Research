import VBInterpolationNorm
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroCollapse

def vbInterpScale (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (((n:ℝ)+1)⁻¹^2)
def vbLow (n : ℕ) (c : ℤ→ℂ) (k : ℤ) := if k.natAbs≤n then c k else 0
def vbHigh (n : ℕ) (c : ℤ→ℂ) (k : ℤ) := if k.natAbs≤n then 0 else c k

theorem vb_interp_le_L2 (n : ℕ) (c : ℤ→ℂ) : vbInterp n c≤vbSpectral 0 c := by
  unfold vbInterp vbSpectral
  apply ENNReal.tsum_le_tsum
  intro k
  exact ENNReal.ofReal_le_ofReal (by
    simp only [coeffWeight,Real.rpow_zero,one_mul]
    exact (mul_le_mul_of_nonneg_right (vb_interp_le_one n k.natAbs) (sq_nonneg _)).trans_eq (one_mul _))

theorem vb_interp_le_H1 (n : ℕ) (c : ℤ→ℂ) : vbInterp n c≤vbInterpScale n*vbSpectral 1 c := by
  unfold vbInterp vbSpectral vbInterpScale
  rw [←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  have h := mul_le_mul_of_nonneg_right (vb_interp_le_ratio n k.natAbs) (sq_nonneg (‖c k‖))
  have hab : (k.natAbs:ℝ)=|(k:ℝ)| := by rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [hab,sq_abs] at h
  rw [←ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by simpa [coeffWeight,mul_left_comm,mul_assoc] using h)

theorem vb_interp_split_exact (n : ℕ) (c : ℤ→ℂ) :
    vbInterp n c=vbSpectral 0 (vbHigh n c)+vbInterpScale n*vbSpectral 1 (vbLow n c) := by
  unfold vbInterp vbSpectral vbInterpScale
  rw [←ENNReal.tsum_mul_left,←ENNReal.tsum_add]
  apply tsum_congr
  intro k
  have hab : (k.natAbs:ℝ)=|(k:ℝ)| := by rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  by_cases hk : k.natAbs ≤ n
  · simp [vbInterpWeight,vbLow,vbHigh,hk,coeffWeight,hab,sq_abs]
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · simp [vbInterpWeight,vbLow,vbHigh,hk,coeffWeight]

theorem vb_interpolate_operator
    (c u : ℤ→ℂ) (l h : ℕ→ℤ→ℂ) (C : ℝ≥0∞)
    (hadd : ∀ n k,u k=l n k+h n k)
    (h1 : ∀ n,vbSpectral 1 (l n)≤C*vbSpectral 1 (vbLow n c))
    (h0 : ∀ n,vbSpectral 0 (h n)≤C*vbSpectral 0 (vbHigh n c)) :
    vbSpectral (1/2) u≤24*C*vbSpectral (1/2) c := by
  have hJ (n : ℕ) : vbInterp n u ≤ 2*C*vbInterp n c := by
    rw [show u=(fun k=>l n k+h n k) from funext (hadd n)]
    apply (vb_interp_add n _ _).trans
    have H := add_le_add ((vb_interp_le_H1 n (l n)).trans (mul_le_mul_left' (h1 n) _)) ((vb_interp_le_L2 n (h n)).trans (h0 n))
    apply (mul_le_mul_left' H 2).trans
    rw [vb_interp_split_exact]
    ring_nf
    apply le_rfl
  have hs := ENNReal.tsum_le_tsum hJ
  rw [ENNReal.tsum_mul_left] at hs
  have H := (vb_interp_norm_sum u).1.trans (hs.trans (mul_le_mul_left' (vb_interp_norm_sum c).2 _))
  have H' := mul_le_mul_left' H 2
  calc
    _ = 2*((1/2:ℝ≥0∞)*vbSpectral (1/2) u) := by
      rw [←mul_assoc]
      have he : (2:ℝ≥0∞)*(1/2)=1 := by simp [div_eq_mul_inv,ENNReal.mul_inv_cancel]
      rw [he,one_mul]
    _ ≤ _ := H'
    _ = _ := by ring

#print axioms vb_interp_split_exact
#print axioms vb_interpolate_operator
end VirasoroFull
