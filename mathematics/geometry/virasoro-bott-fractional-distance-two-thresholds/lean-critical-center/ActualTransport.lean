import CriticalFourier
import PeriodicFourier
import FourierProduct

open AddCircle MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace VirasoroCritical
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- Identification of the actual Fourier contribution of the physical
product u * bₓ with the absolutely convergent transport double series. -/
theorem physical_transport_double_series
    (u b b' b'' b''' : C(AddCircle (2*Real.pi),ℂ))
    (hb : ∀ x : ℝ, HasDerivAt (fun y : ℝ => b y) (b' x) x)
    (hb' : ∀ x : ℝ, HasDerivAt (fun y : ℝ => b' y) (b'' x) x)
    (hb'' : ∀ x : ℝ, HasDerivAt (fun y : ℝ => b'' y) (b''' x) x)
    (ha : Summable fun p : ℤ×ℤ =>
      ‖transportEntry (fourierCoeff u) (fourierCoeff b) p.1 p.2‖) :
    (∑' k : ℤ, (Complex.ofReal |(k:ℝ)| * conj (fourierCoeff b k) *
      fourierCoeff (u*b' : C(AddCircle (2*Real.pi),ℂ)) k).re) =
      ∑' p : ℤ×ℤ, (transportEntry (fourierCoeff u) (fourierCoeff b) p.1 p.2).re := by
  let G := fun p : ℤ×ℤ => transportEntry (fourierCoeff u) (fourierCoeff b) p.1 p.2
  let R := fun p : ℤ×ℤ => (G p).re
  have hR : Summable R := Complex.reCLM.summable ha.of_norm
  have hb's := haar_fourier_summable_of_two_derivatives b' b'' b''' hb' hb''
  change _ = ∑' p, R p
  rw [hR.tsum_prod]
  apply tsum_congr
  intro k
  have hnorm : Summable (fun l : ℤ => ‖fourierCoeff u (k-l) * fourierCoeff b' l‖) := by
    have hu (n : ℤ) : ‖fourierCoeff u n‖ ≤ ‖u‖ := by
      unfold fourierCoeff
      have H := norm_integral_le_of_norm_le_const (μ := haarAddCircle (T := 2*Real.pi))
        (f := fun x : AddCircle (2*Real.pi) => fourier (-n) x • u x) (C := ‖u‖)
        (Filter.Eventually.of_forall fun x => by
          rw [norm_smul, show ‖fourier (-n) x‖ = 1 by simp, one_mul]
          exact ContinuousMap.norm_coe_le_norm u x)
      simpa using H
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (hb's.norm.mul_left ‖u‖)
    intro l
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _)
  have hscale := hnorm.of_norm.mul_left (Complex.ofReal |(k:ℝ)| * conj (fourierCoeff b k))
  have hterm (l : ℤ) : (Complex.ofReal |(k:ℝ)| * conj (fourierCoeff b k)) *
       (fourierCoeff u (k-l) * fourierCoeff b' l) = G (k,l) := by
    rw [haar_fourier_periodic_derivative b b' hb b'.continuous]
    unfold G transportEntry
    ring
  rw [circle_fourier_mul u b' hb's, ← hnorm.of_norm.tsum_mul_left]
  exact (Complex.reCLM.map_tsum hscale).trans (tsum_congr fun l => congrArg Complex.re (hterm l))
#print axioms physical_transport_double_series
end VirasoroCritical
end
