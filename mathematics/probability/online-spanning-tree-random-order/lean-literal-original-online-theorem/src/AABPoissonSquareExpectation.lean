import AABPoissonActualPathSquare
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid

theorem poissonRectangle_square_expectation {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (ν : Measure X)
    (S Q U V : (k : ℕ) → (Fin k → X) → ℝ)
    (hQ : ∀ k, Integrable (Q k) (Measure.pi fun _ : Fin k => ν))
    (hU : ∀ k, Integrable (U k) (Measure.pi fun _ : Fin k => ν))
    (hV : ∀ k, Integrable (V k) (Measure.pi fun _ : Fin k => ν))
    (sQ : Summable (fun k => poissonPMFReal r k * ∫ x,Q k x ∂Measure.pi (fun _ : Fin k => ν)))
    (sU : Summable (fun k => poissonPMFReal r k * ∫ x,U k x ∂Measure.pi (fun _ : Fin k => ν)))
    (sV : Summable (fun k => poissonPMFReal r k * ∫ x,V k x ∂Measure.pi (fun _ : Fin k => ν)))
    (hS : ∀ k, ∀ᵐ x ∂Measure.pi (fun _ : Fin k => ν), S k x = Q k x + 2*U k x - 2*V k x)
    (hUV : poissonRectangleExpected r ν U = poissonRectangleExpected r ν V) :
    poissonRectangleExpected r ν S = poissonRectangleExpected r ν Q := by
  let a (F : (k : ℕ) → (Fin k → X) → ℝ) (k : ℕ) :=
    poissonPMFReal r k * ∫ x,F k x ∂Measure.pi (fun _ : Fin k => ν)
  have hs (k : ℕ) : a S k = a Q k + 2*a U k - 2*a V k := by
    dsimp [a]
    rw [integral_congr_ae (hS k)]
    have hi : Integrable (fun x => Q k x + 2*U k x) (Measure.pi fun _ : Fin k => ν) :=
      (hQ k).add ((hU k).const_mul 2)
    rw [integral_sub hi ((hV k).const_mul 2),
      integral_add (hQ k) ((hU k).const_mul 2), integral_const_mul, integral_const_mul]
    ring
  change (∑' k, a U k) = (∑' k, a V k) at hUV
  change (∑' k, a S k) = (∑' k, a Q k)
  simp_rw [hs]
  rw [Summable.tsum_sub (sQ.add (sU.mul_left 2)) (sV.mul_left 2),
    Summable.tsum_add sQ (sU.mul_left 2), tsum_mul_left, tsum_mul_left, hUV]
  ring

#print axioms poissonRectangle_square_expectation
end AABFluid
