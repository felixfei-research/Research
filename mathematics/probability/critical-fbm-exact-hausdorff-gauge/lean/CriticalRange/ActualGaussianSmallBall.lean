import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The actual Gaussian small-ball estimate used after finite Gaussian
regression: under the true joint product of normal coordinate laws the
bound is uniform in every mean and in every variance above a positive
floor. This does not assume a small-ball inequality. Passing from the
fBM law and Pitt's variance to this product after conditioning is a
different theorem. -/

open Set MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal NNReal BigOperators
namespace CriticalRange

noncomputable section

private theorem gaussianPDF_le_uniform (m x a : ℝ) (v : ℝ≥0)
    (ha : 0 < a) (hv : a ≤ (v:ℝ)) :
    gaussianPDF m v x ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi * a))⁻¹) := by
  have hcoef : 0 < (2:ℝ)*Real.pi := mul_pos (by norm_num) Real.pi_pos
  have h₁ : 0 < 2 * Real.pi * a := mul_pos hcoef ha
  have h₂ : 0 < 2 * Real.pi * (v:ℝ) := mul_pos hcoef (ha.trans_le hv)
  have hs₁ : 0 < Real.sqrt (2 * Real.pi * a) := Real.sqrt_pos.2 h₁
  have horder : Real.sqrt (2 * Real.pi * a) ≤ Real.sqrt (2 * Real.pi * (v:ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv hcoef.le)
  have hExp : Real.exp (-(x-m)^2/(2*(v:ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (mul_nonneg (by norm_num) (ha.trans_le hv).le))
  have hp : 0 ≤ (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hinv : (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹ ≤ (Real.sqrt (2*Real.pi*a))⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hs₁ horder
  unfold gaussianPDF gaussianPDFReal
  exact ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_right hp hExp).trans hinv)

theorem gaussianReal_centered_interval_le_uniform (m r a : ℝ) (v : ℝ≥0)
    (hr : 0 ≤ r) (ha : 0 < a) (hv : a ≤ (v:ℝ)) :
    gaussianReal m v (Icc (-r) r) ≤
      ENNReal.ofReal (2*r/Real.sqrt (2*Real.pi*a)) := by
  have hpos : 0 < (v:ℝ) := ha.trans_le hv
  have hv0 : v ≠ 0 := fun h => by simp only [h,NNReal.coe_zero,lt_irrefl] at hpos
  rw [gaussianReal_apply m hv0]
  let C := (Real.sqrt (2*Real.pi*a))⁻¹
  have hC : 0 ≤ C := inv_nonneg.mpr (Real.sqrt_nonneg _)
  calc
    _ ≤ ∫⁻ _ in Icc (-r) r, ENNReal.ofReal C :=
      setLIntegral_mono measurable_const (fun x _ => gaussianPDF_le_uniform m x a v ha hv)
    _ = ENNReal.ofReal C * volume (Icc (-r) r) := setLIntegral_const _ _
    _ = _ := by
      rw [Real.volume_Icc,← ENNReal.ofReal_mul hC]
      congr 1
      unfold C
      ring

def gaussianCoordinateProduct (d : ℕ) (m : Fin d → ℝ) (v : Fin d → ℝ≥0) :
    Measure (Fin d → ℝ) :=
  Measure.pi (fun i => gaussianReal (m i) (v i))

/-- A true centered Euclidean-ball upper estimate for actual independent
normal coordinates, with varying means and variances. Cap by probability
one even when the density estimate is larger. -/
theorem gaussian_product_euclidean_small_ball (d : ℕ)
    (m : Fin d → ℝ) (v : Fin d → ℝ≥0) (r a : ℝ)
    (hr : 0 ≤ r) (ha : 0 < a) (hv : ∀ i, a ≤ (v i:ℝ)) :
    gaussianCoordinateProduct d m v
      {x : Fin d → ℝ | ‖(toLp (2:ℝ≥0∞) x : EuclideanSpace ℝ (Fin d))‖ ≤ r} ≤
      min 1 ((ENNReal.ofReal (2*r/Real.sqrt (2*Real.pi*a)))^d) := by
  let U : Set (Fin d → ℝ) :=
    {x | ‖(toLp (2:ℝ≥0∞) x : EuclideanSpace ℝ (Fin d))‖ ≤ r}
  let B : Set (Fin d → ℝ) := Set.pi univ (fun _ => Icc (-r) r)
  have hUB : U ⊆ B := by
    intro x hx
    refine Set.mem_pi.mpr (fun i _ => abs_le.mp ?_)
    have hi : ‖(toLp (2:ℝ≥0∞) x : EuclideanSpace ℝ (Fin d)) i‖ ≤
        ‖(toLp (2:ℝ≥0∞) x : EuclideanSpace ℝ (Fin d))‖ :=
      PiLp.norm_apply_le (toLp (2:ℝ≥0∞) x) i
    exact (by simpa only [PiLp.toLp_apply,Real.norm_eq_abs] using hi :
      |x i| ≤ ‖(toLp (2:ℝ≥0∞) x : EuclideanSpace ℝ (Fin d))‖).trans hx
  apply le_min
  · exact (measure_mono (Set.subset_univ U)).trans_eq
      (show gaussianCoordinateProduct d m v univ = 1 by
        unfold gaussianCoordinateProduct
        exact measure_univ)
  · calc
      _ ≤ gaussianCoordinateProduct d m v B := measure_mono hUB
      _ = ∏ i : Fin d, gaussianReal (m i) (v i) (Icc (-r) r) := by
        exact Measure.pi_pi _ _
      _ ≤ ∏ _ : Fin d, ENNReal.ofReal (2*r/Real.sqrt (2*Real.pi*a)) :=
        Finset.prod_le_prod' (fun i _ =>
          gaussianReal_centered_interval_le_uniform (m i) r a (v i) hr ha (hv i))
      _ = _ := by simp

end
end CriticalRange
