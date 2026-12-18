import PeriodicFourier
import FourierProduct

open AddCircle MeasureTheory
noncomputable section
namespace VirasoroCritical
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem periodic_derivative_pairing_critical
    (u u' b b' b'' b''' : C(AddCircle (2*Real.pi),ℂ))
    (hu : ∀ x : ℝ, HasDerivAt (fun y : ℝ => u y) (u' x) x)
    (hb : ∀ x : ℝ, HasDerivAt (fun y : ℝ => b y) (b' x) x)
    (hb' : ∀ x : ℝ, HasDerivAt (fun y : ℝ => b' y) (b'' x) x)
    (hb'' : ∀ x : ℝ, HasDerivAt (fun y : ℝ => b'' y) (b''' x) x)
    (huS : Summable fun i : ℤ => |(i:ℝ)| ^ 3 * ‖fourierCoeff u (-i)‖ ^ 2)
    (hbS : Summable fun i : ℤ => |(i:ℝ)| * ‖fourierCoeff b i‖ ^ 2) :
    ‖∫ t : AddCircle (2 * Real.pi), u' t * b' t ∂haarAddCircle‖ ≤
      Real.sqrt (∑' i : ℤ, |(i:ℝ)| ^ 3 * ‖fourierCoeff u (-i)‖ ^ 2) *
      Real.sqrt (∑' i : ℤ, |(i:ℝ)| * ‖fourierCoeff b i‖ ^ 2) := by
  let a := fun i : ℤ => |(i:ℝ)| * Real.sqrt |(i:ℝ)| * ‖fourierCoeff u (-i)‖
  let c := fun i : ℤ => Real.sqrt |(i:ℝ)| * ‖fourierCoeff b i‖
  have ha (i : ℤ) : a i ^ 2 = |(i:ℝ)| ^ 3 * ‖fourierCoeff u (-i)‖ ^ 2 := by
    dsimp [a]
    rw [mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg _)]
    ring
  have hc (i : ℤ) : c i ^ 2 = |(i:ℝ)| * ‖fourierCoeff b i‖ ^ 2 := by
    dsimp [c]
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
  rw [← funext ha] at huS
  rw [← funext hc] at hbS
  simp_rw [← ha, ← hc]
  refine actual_pairing_from_coefficients u' b'
    (haar_fourier_summable_of_two_derivatives b' b'' b''' hb' hb'')
    a c (fun _ => by dsimp [a]; positivity) (fun _ => by dsimp [c]; positivity)
    huS hbS ?_
  intro i
  rw [haar_fourier_periodic_derivative u u' hu u'.continuous,
      haar_fourier_periodic_derivative b b' hb b'.continuous]
  simp only [norm_mul, Complex.norm_I, mul_one, Int.cast_neg, norm_neg, Complex.norm_intCast]
  dsimp [a,c]
  have hs : Real.sqrt |(i:ℝ)| * Real.sqrt |(i:ℝ)| = |(i:ℝ)| := Real.mul_self_sqrt (abs_nonneg _)
  apply le_of_eq
  calc
    _ = (|(i:ℝ)| * (Real.sqrt |(i:ℝ)| * Real.sqrt |(i:ℝ)|)) *
        (‖fourierCoeff u (-i)‖ * ‖fourierCoeff b i‖) := by rw [hs]; ring
    _ = _ := by ring
#print axioms periodic_derivative_pairing_critical
end VirasoroCritical
