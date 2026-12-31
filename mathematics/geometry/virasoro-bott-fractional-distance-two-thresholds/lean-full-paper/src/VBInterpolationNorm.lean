import VBInterpolationWeight
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroCollapse

def vbSpectral (s : ℝ) (c : ℤ→ℂ) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (coeffWeight s k*‖c k‖^2)

def vbInterp (n : ℕ) (c : ℤ→ℂ) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (vbInterpWeight n k.natAbs * ‖c k‖^2)

theorem vb_size_bounds (k : ℤ) :
    coeffWeight (1/2) k≤(k.natAbs:ℝ)+1 ∧
      (k.natAbs:ℝ)+1≤2*coeffWeight (1/2) k := by
  unfold coeffWeight
  rw [← Real.sqrt_eq_rpow]
  have hab : (k.natAbs:ℝ)=|(k:ℝ)| := by rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [hab]
  have h := Real.sq_sqrt (show 0≤1+(k:ℝ)^2 by positivity)
  have h₀ := Real.sqrt_nonneg (1+(k:ℝ)^2)
  have h₁ : |(k:ℝ)|≤√(1+(k:ℝ)^2) := (Real.le_sqrt (abs_nonneg _) (by positivity)).2 (by rw [sq_abs]; linarith)
  have h₂ : 1≤√(1+(k:ℝ)^2) := (Real.le_sqrt zero_le_one (by positivity)).2 (by nlinarith [sq_nonneg (k:ℝ)])
  refine ⟨(Real.sqrt_le_iff).2 ⟨by positivity,?_⟩,by linarith⟩
  nlinarith only [sq_abs (k:ℝ),abs_nonneg (k:ℝ)]

theorem vb_interp_norm_sum (c : ℤ→ℂ) :
    (1/2:ℝ≥0∞)*vbSpectral (1/2) c ≤ ∑' n, vbInterp n c ∧
      (∑' n, vbInterp n c)≤6*vbSpectral (1/2) c := by
  unfold vbInterp vbSpectral
  rw [ENNReal.tsum_comm]
  constructor
  · rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro k
    simp_rw [ENNReal.ofReal_mul (vb_interp_nonneg _ _),ENNReal.tsum_mul_right]
    have H := vb_interp_sum_lower k.natAbs
    rw [ENNReal.ofReal_mul (show 0≤coeffWeight (1/2) k by unfold coeffWeight; positivity)]
    rw [←mul_assoc]
    apply mul_le_mul_right'
    have H' := ENNReal.ofReal_le_ofReal (show (1/2:ℝ)*coeffWeight (1/2) k≤((k.natAbs:ℝ)+1)/2 by linarith [(vb_size_bounds k).1])
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/2)] at H'
    have he : ENNReal.ofReal (1/2:ℝ)=(1/2:ℝ≥0∞) := by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]; norm_num
    rw [he] at H'
    exact H'.trans H
  · rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro k
    simp_rw [ENNReal.ofReal_mul (vb_interp_nonneg _ _),ENNReal.tsum_mul_right]
    rw [ENNReal.ofReal_mul (show 0≤coeffWeight (1/2) k by unfold coeffWeight; positivity),←mul_assoc]
    apply mul_le_mul_right'
    apply (vb_interp_sum_upper k.natAbs).trans
    have H := ENNReal.ofReal_le_ofReal (show 3*((k.natAbs:ℝ)+1)≤6*coeffWeight (1/2) k by linarith [(vb_size_bounds k).2])
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤6),ENNReal.ofReal_ofNat] at H
    exact H

theorem vb_interp_add (n : ℕ) (c d : ℤ→ℂ) :
    vbInterp n (fun k=>c k+d k)≤2*(vbInterp n c+vbInterp n d) := by
  unfold vbInterp
  rw [← ENNReal.tsum_add,←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  have H : ‖c k+d k‖^2≤2*(‖c k‖^2+‖d k‖^2) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (c k) (d k)) 2
    nlinarith only [h,sq_nonneg (‖c k‖-‖d k‖)]
  have h := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left H (vb_interp_nonneg n k.natAbs))
  rw [show vbInterpWeight n k.natAbs*(2*(‖c k‖^2+‖d k‖^2))=2*(vbInterpWeight n k.natAbs*‖c k‖^2+vbInterpWeight n k.natAbs*‖d k‖^2) by ring,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
    ENNReal.ofReal_add (mul_nonneg (vb_interp_nonneg n k.natAbs) (sq_nonneg _):0≤vbInterpWeight n k.natAbs*‖c k‖^2) (mul_nonneg (vb_interp_nonneg n k.natAbs) (sq_nonneg _):0≤vbInterpWeight n k.natAbs*‖d k‖^2),
    ENNReal.ofReal_ofNat] at h
  exact h

#print axioms vb_interp_norm_sum
#print axioms vb_interp_add
end VirasoroFull
