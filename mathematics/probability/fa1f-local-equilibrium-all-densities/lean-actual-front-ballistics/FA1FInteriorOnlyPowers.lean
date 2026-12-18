import FA1FInteriorOnlyGenerator
open scoped BigOperators
noncomputable section
namespace FA1FFront

def interiorCylinderPower (q : ℝ) (m : ℕ) (f : State→ℝ) : ℕ→State→ℝ
  | 0 => f
  | k+1 => interiorGenerator (m+k) q (interiorCylinderPower q m f k)

lemma interiorCylinderPower_prefix (q : ℝ) (m : ℕ) (f : State→ℝ) (hf : prefixObservable m f) (k : ℕ) :
    prefixObservable (m+k) (interiorCylinderPower q m f k) := by
  induction k with
  | zero => simpa [interiorCylinderPower]
  | succ k ih =>
    simpa only [interiorCylinderPower,Nat.add_succ] using
      interiorGenerator_prefix (m+k) q (interiorCylinderPower q m f k) ih

/-- Every finite physical truncation has exactly the same first k Taylor coefficients
on the cylinder test, once the discarded site is beyond the k-step influence region. -/
lemma interiorMatrixGenerator_iterate_exact (m N k : ℕ) (hN : m+k≤N) (q : ℝ)
    (f : State→ℝ) (hf : prefixObservable m f) (x : State) :
    (interiorMatrixGenerator N q)^[k] (f ∘ extendState N) (restrictState N x) =
      interiorCylinderPower q m f k x := by
  induction k generalizing x with
  | zero =>
    exact hf _ _ (fun i hi=>extend_restrict_eq x (hi.trans_le (by simpa using hN)))
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have E : (interiorMatrixGenerator N q)^[k] (f ∘ extendState N) =
        interiorCylinderPower q m f k ∘ extendState N := by
      funext u
      have E := ih (by omega) (extendState N u)
      rwa [restrict_extend] at E
    rw [E]
    exact interiorMatrixGenerator_consistent (m+k) N (by omega) q _
      (interiorCylinderPower_prefix q m f hf k) x

lemma interiorCylinderPower_factorial_bound (q : ℝ) (m k : ℕ) (f : State→ℝ) {C : ℝ}
    (hq : 0≤q) (hQ : q≤1) (hC : 0≤C) (hf : ∀ x,|f x|≤C) (x : State) :
    |interiorCylinderPower q m f k x| ≤ C*2^k*((m+k).factorial:ℝ)/(m.factorial:ℝ) := by
  induction k generalizing x with
  | zero =>
    simp only [interiorCylinderPower,pow_zero,Nat.add_zero,mul_one]
    rw [mul_div_cancel_right₀ _ (by positivity : (m.factorial:ℝ)≠0)]
    exact hf x
  | succ k ih =>
    simp only [interiorCylinderPower]
    have hP : 0≤C*2^k*((m+k).factorial:ℝ)/(m.factorial:ℝ) := by positivity
    apply (interiorGenerator_bound (m+k) q _ hq hQ hP ih x).trans_eq
    simp only [Nat.add_zero,Nat.add_succ,Nat.factorial_succ,pow_succ]
    push_cast
    ring

end FA1FFront
