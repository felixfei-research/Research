import HairerMaxwell

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal
namespace HairerCritical

/-- A marginal of the two-bath Maxwell factor, tested on one coordinate
at a time. The displacement depends on the non-bath state only. -/
theorem maxwell_product_cancel
    {W B : Type*} [MeasurableSpace W] [MeasurableSpace B] (μ : ℕ → Measure W)
    [∀ j, IsProbabilityMeasure (μ j)]
    (ν : ℕ → Measure (W×B)) [∀ j, IsProbabilityMeasure (ν j)]
    (M : Measure B) [IsProbabilityMeasure M] (readout : B→ℝ) (hread : Measurable readout)
    (T : ℝ≥0) (hgauss : ∀ u, (∫ b, phase u (readout b) ∂M) =
      (Real.exp (-(T:ℝ)*u^2/2):ℂ)) (V : ℕ→W×B→ℝ) (D : ℕ→W→ℝ)
    (hTV : ∀ f : ℕ→W×B→ℂ, (∀ j, Measurable (f j)) → (∀ j z, ‖f j z‖≤1) →
      Tendsto (fun j => (∫ z, f j z ∂ν j) -
        ∫ z, f j z ∂(μ j).prod M) atTop (𝓝 0))
    (hD : ∀ j, Measurable (D j))
    (hinv : ∀ u : ℝ, Tendsto (fun j => ∫ z, phase u (V j z) ∂ν j)
      atTop (𝓝 ((Real.exp (-(T:ℝ)*u^2/2):ℂ))))
    (hshift : ∀ u : ℝ, Tendsto (fun j =>
      (∫ z, phase u (V j z) ∂ν j) - ∫ z, phase u (readout z.2+D j z.1) ∂ν j) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ w, min 1 ((D j w)^2) ∂μ j) atTop (𝓝 0) := by
  apply integral_characteristic_to_clipped μ D hD
  intro u
  let F (j : ℕ) (z : W×B) := phase u (readout z.2+D j z.1)
  have hF (j) : Measurable (F j) := by have := hD j; unfold F phase; fun_prop
  have hT := hTV F hF (fun _ _ => (norm_phase _ _).le)
  let a : ℂ := Real.exp (-(T:ℝ)*u^2/2)
  have ha : a≠0 := by simp [a]
  have h1 := (hinv u).sub (hshift u)
  have h2 : Tendsto (fun j => ∫ z, F j z ∂ν j) atTop (𝓝 a) := by
    simpa [F,a,sub_sub_cancel] using h1
  have h3 := h2.sub hT
  have h4 : Tendsto (fun j => ∫ z, F j z ∂(μ j).prod M) atTop (𝓝 a) := by
    simpa [sub_sub_cancel] using h3
  have hexact j : (∫ z, F j z ∂(μ j).prod M) =
      (∫ w, phase u (D j w) ∂μ j)*a := by
    simp only [F,phase_add]
    rw [show (fun z : W×B => phase u (readout z.2)*phase u (D j z.1)) =
         (fun z => phase u (D j z.1)*phase u (readout z.2)) by funext z; ring]
    rw [integral_prod_mul (μ:=μ j) (ν:=M) (fun w => phase u (D j w)) (fun b => phase u (readout b)),hgauss]
  have h5 := h4.div_const a
  rw [div_self ha] at h5
  conv at h5 =>
    enter [1,j]
    rw [hexact j,mul_div_cancel_right₀ _ ha]
  exact h5

end HairerCritical
