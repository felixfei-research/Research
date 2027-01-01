import RobinWeakH1Equivalence
import EndoRectMassCompact
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import SteklovIntervalFTCGap

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal Interval BigOperators
namespace RobinFull
variable {dim : ℕ}

def gradientSq (f : Point dim → ℝ) (x : Point dim) : ℝ :=
  ∑ i : Fin dim, (bulkPartial i f x)^2

theorem gradient_sq_continuous {u : Point dim → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (gradientSq u) := continuous_finset_sum _ fun i _ => (partial_continuous hu i).pow 2

theorem gradient_sq_nonneg (u : Point dim → ℝ) (x : Point dim) : 0 ≤ gradientSq u x :=
  Finset.sum_nonneg fun i _ => sq_nonneg _

theorem euclidean_reconstruct (x : Point dim) :
    (∑ i : Fin dim, x i • EuclideanSpace.single i (1:ℝ)) = x := by
  ext i
  change (EuclideanSpace.projₗ i) (∑ j : Fin dim, x j • EuclideanSpace.single j (1:ℝ)) = x i
  rw [map_sum]
  simp [map_smul,EuclideanSpace.single_apply]

theorem derivative_bound (x : Point dim) (A : Point dim →L[ℝ] ℝ) :
    (A x)^2 ≤ ‖x‖^2 * (∑ i : Fin dim, (A (EuclideanSpace.single i (1:ℝ)))^2) := by
  have h : A x = ∑ i : Fin dim, x i * A (EuclideanSpace.single i (1:ℝ)) := by
    conv_lhs => rw [← euclidean_reconstruct x]
    simp [map_sum,map_smul,smul_eq_mul]
  rw [h,EuclideanSpace.norm_sq_eq]
  simpa [Real.norm_eq_abs,sq_abs] using (Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin dim)) (fun i => x i) (fun i => A (EuclideanSpace.single i (1:ℝ))))

theorem derivative_radius_bound {x : Point dim} {R : ℝ} (hR : 0≤R) (hx : ‖x‖ ≤ R)
    (A : Point dim →L[ℝ] ℝ) :
    (A x)^2 ≤ R^2 * (∑ i : Fin dim, (A (EuclideanSpace.single i (1:ℝ)))^2) :=
  (derivative_bound x A).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx 2)
    (Finset.sum_nonneg fun i _ => sq_nonneg _))

def smoothEnergy (K : Region dim) (u : Point dim → ℝ) : ℝ≥0∞ :=
  ∫⁻ z in K.carrier, ENNReal.ofReal (gradientSq u z)

theorem smooth_energy_link (K : Region dim) {u : Point dim → ℝ} (hu : ContDiff ℝ 1 u) :
    smoothEnergy K u = ∑ i : Fin dim, ENNReal.ofReal ‖partialMap K.carrier i (regionJet K u hu)‖ ^ 2 := by
  unfold smoothEnergy gradientSq
  simp_rw [regionJet_partial,SharpSteklov.steklov_memLp_norm_lintegral]
  rw [show (fun z => ENNReal.ofReal (∑ i : Fin dim, bulkPartial i u z ^ 2)) =
    fun z => ∑ i : Fin dim, ENNReal.ofReal (bulkPartial i u z ^ 2) by
      funext z
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _) ] ]
  rw [lintegral_finset_sum]
  intro i hi
  exact ENNReal.measurable_ofReal.comp ((partial_continuous hu i).pow 2).measurable

#print axioms derivative_bound
#print axioms smooth_energy_link
end RobinFull
