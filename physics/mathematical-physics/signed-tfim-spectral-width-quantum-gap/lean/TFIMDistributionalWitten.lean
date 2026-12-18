import TFIMAdjointCommutator
import TFIMGibbsGradientClosure
namespace SignedTFIM
open MeasureTheory
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
  [MeasurableSpace E]

/-- Exact transposition on one vector component: a scalar solution and its weak
gradient give the distributional Witten equation. No vector-energy regularity
or operator-core claim is made here. -/
theorem distributional_witten_coordinate (basis : I → E) (V φ u f g : E → ℝ)
    (q : I → E → ℝ) (ν : Measure E) (mass : ℝ) (i : I)
    (hV : ContDiff ℝ 3 V) (hφ : ContDiff ℝ 3 φ)
    (hScalar : (∫ x, u x * (gibbsGenerator basis V (adjD V (basis i) φ) x +
        mass * adjD V (basis i) φ x) ∂ν) = ∫ x, f x * adjD V (basis i) φ x ∂ν)
    (hGradMain : (∫ x, q i x * (gibbsGenerator basis V φ x + mass * φ x) ∂ν) =
      ∫ x, u x * (adjD V (basis i) (gibbsGenerator basis V φ) x + mass * adjD V (basis i) φ x) ∂ν)
    (hGradHess : ∀ j, (∫ x, q j x * (dirD (basis j) (dirD (basis i) V) x * φ x) ∂ν) =
      ∫ x, u x * adjD V (basis j) (fun y => dirD (basis j) (dirD (basis i) V) y * φ y) x ∂ν)
    (hForce : (∫ x, g x * φ x ∂ν) = ∫ x, f x * adjD V (basis i) φ x ∂ν)
    (hMain : Integrable (fun x => u x * (adjD V (basis i) (gibbsGenerator basis V φ) x +
      mass * adjD V (basis i) φ x)) ν)
    (hHess : ∀ j, Integrable (fun x =>
      u x * adjD V (basis j) (fun y => dirD (basis j) (dirD (basis i) V) y * φ y) x) ν) :
    (∫ x, q i x * (gibbsGenerator basis V φ x + mass * φ x) ∂ν) +
      (∑ j, ∫ x, q j x * (dirD (basis j) (dirD (basis i) V) x * φ x) ∂ν) =
      ∫ x, g x * φ x ∂ν := by
  rw [hGradMain, hForce, ← hScalar]
  simp_rw [hGradHess]
  rw [← integral_finset_sum _ (fun j _ => hHess j)]
  rw [← integral_add hMain (integrable_finset_sum _ (fun j _ => hHess j))]
  apply integral_congr_ae
  filter_upwards with x
  rw [gibbsGenerator_adjoint_commutator basis V φ hV hφ (basis i) x]
  rw [← Finset.mul_sum]
  ring

#print axioms distributional_witten_coordinate
end SignedTFIM
