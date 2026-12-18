import BBMAngularMultiplier
import Mathlib.MeasureTheory.Function.JacobianOneDim

open scoped ENNReal
open MeasureTheory Set Filter Topology
noncomputable section
namespace BBMAngular

def criticalTest (p : ℝ) (L : ℝ→ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Ioi (1:ℝ),ENNReal.ofReal (1/(L y)^(1/p))

def radialCrossingTest (p : ℝ) (L : ℝ→ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (Real.exp 1),ENNReal.ofReal (1/(t*(L (Real.log t))^(1/p)))

theorem critical_test_log_change (p : ℝ) (L : ℝ→ℝ) (hL : ∀ y≥1,0<L y) :
    criticalTest p L=radialCrossingTest p L := by
  have hs : Real.log '' Ioi (Real.exp 1)=Ioi (1:ℝ) := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      have hh := Real.log_lt_log (Real.exp_pos 1) ht
      rwa [Real.log_exp] at hh
    · intro hy
      exact ⟨Real.exp y,Real.exp_lt_exp.mpr hy,Real.log_exp _⟩
  have hD (t : ℝ) (ht : t∈Ioi (Real.exp 1)) :
      HasDerivWithinAt Real.log (1/t) (Ioi (Real.exp 1)) t := by
    have h0 : 0<t := (Real.exp_pos 1).trans ht
    simpa only [one_div] using (Real.hasDerivAt_log h0.ne').hasDerivWithinAt
  have hM : MonotoneOn Real.log (Ioi (Real.exp 1)) :=
    fun x hx y _ hxy=>Real.log_le_log ((Real.exp_pos 1).trans hx) hxy
  have hc := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi hD hM
    (fun y : ℝ=>ENNReal.ofReal (1/(L y)^(1/p)))
  rw [hs] at hc
  unfold criticalTest radialCrossingTest
  rw [hc]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  have ht0 : 0<t := (Real.exp_pos 1).trans ht
  rw [←ENNReal.ofReal_mul (by positivity : (0:ℝ)≤1/t)]
  congr 1
  rw [one_div_mul_one_div]

#print axioms critical_test_log_change
end BBMAngular
