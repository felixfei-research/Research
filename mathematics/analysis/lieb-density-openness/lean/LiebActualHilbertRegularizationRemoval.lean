import LiebActualHilbertNormStrongGradient

/-! Remove the genuine smooth regularization of the Hilbert norm in
both values and the represented derivative. This supplies the strong
limit used by the closed weak derivative graph. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_regularized_Hilbert_direction_measurable
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ : Measure X) (U : X→H) (hU : AEStronglyMeasurable U μ) (ε : ℝ) :
    AEStronglyMeasurable (fun x=>actualRegularizedHilbertDirection ε (U x)) μ := by
  have hQ : AEStronglyMeasurable (fun x=>‖U x‖^2+ε^2) μ := (hU.norm.pow 2).add aestronglyMeasurable_const
  have hS : AEStronglyMeasurable (fun x=>Real.sqrt (‖U x‖^2+ε^2)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hQ
  have hInv : AEMeasurable (fun x=>(Real.sqrt (‖U x‖^2+ε^2))⁻¹) μ := hS.aemeasurable.inv
  exact hInv.aestronglyMeasurable.smul hU

theorem actual_Hilbert_norm_value_strong
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    (μ : Measure X) (U : ℕ→X→H) (u : X→H)
    (hUm : ∀ n,AEStronglyMeasurable (U n) μ) (hum : AEStronglyMeasurable u μ)
    (hI : ∀ n,Integrable (fun x=>‖U n x-u x‖^2) μ)
    (hS : Tendsto (fun n=>∫ x,‖U n x-u x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,(‖U n x‖-‖u x‖)^2 ∂μ) atTop (𝓝 0) := by
  have hB (n x) : (‖U n x‖-‖u x‖)^2≤‖U n x-u x‖^2 := by
    have h1 := norm_sub_norm_le (U n x) (u x)
    have h2 := norm_sub_norm_le (u x) (U n x)
    rw [norm_sub_rev] at h2
    have h : |‖U n x‖-‖u x‖|≤‖U n x-u x‖ := abs_le.mpr ⟨by linarith only [h2],h1⟩
    have h3 := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h
    simpa only [sq_abs] using h3
  have hJ (n) : Integrable (fun x=>(‖U n x‖-‖u x‖)^2) μ := by
    apply (hI n).mono' (((hUm n).norm.sub hum.norm).pow 2)
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hB n x
  exact squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) (fun n=>integral_mono (hJ n) (hI n) (hB n)) hS

theorem actual_Hilbert_regularized_value_L2
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    (μ : Measure X) (u : X→H) (hum : AEStronglyMeasurable u μ)
    (hu : Integrable (fun x=>‖u x‖^2) μ)
    (ε : ℕ→ℝ) (hε : ∀ n,0<ε n) (hεL : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,(actualRegularizedHilbertNorm (ε n) (u x)-‖u x‖)^2 ∂μ) atTop (𝓝 0) := by
  let F (n : ℕ) (x : X) := (actualRegularizedHilbertNorm (ε n) (u x)-‖u x‖)^2
  have hM (n) : AEStronglyMeasurable (F n) μ := by
    have hQ : AEStronglyMeasurable (fun x=>‖u x‖^2+(ε n)^2) μ := (hum.norm.pow 2).add aestronglyMeasurable_const
    exact (((Real.continuous_sqrt.comp_aestronglyMeasurable hQ).sub aestronglyMeasurable_const).sub hum.norm).pow 2
  have hB (n) : ∀ᵐ x ∂μ,‖F n x‖≤‖u x‖^2 := by
    filter_upwards [] with x
    have h := actual_Hilbert_norm_regularized_value (ε n) (hε n).le (u x)
    have h' : |actualRegularizedHilbertNorm (ε n) (u x)-‖u x‖|≤‖u x‖ :=
      abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2.1,norm_nonneg (u x)]⟩
    unfold F
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h'
  have hL : ∀ᵐ x ∂μ,Tendsto (fun n=>F n x) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [] with x
    have hQ : Tendsto (fun n=>‖u x‖^2+(ε n)^2) atTop (𝓝 (‖u x‖^2)) := by
      simpa only [zero_pow (by norm_num : (2:ℕ)≠0),add_zero] using
        (tendsto_const_nhds (x:=‖u x‖^2)).add (hεL.pow 2)
    have hS := (Real.continuous_sqrt.tendsto _).comp hQ
    have hE := ((hS.sub hεL).sub (tendsto_const_nhds (x:=‖u x‖))).pow 2
    simpa [F,actualRegularizedHilbertNorm,Real.sqrt_sq (norm_nonneg _)] using hE
  have h := tendsto_integral_of_dominated_convergence _ hM hu hB hL
  simpa only [F,integral_zero] using h

theorem actual_Hilbert_regularized_gradient_L2
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure X) (u w : X→H)
    (hum : AEStronglyMeasurable u μ) (hwm : AEStronglyMeasurable w μ)
    (hw : Integrable (fun x=>‖w x‖^2) μ)
    (ε : ℕ→ℝ) (hε : ∀ n,0<ε n) (hεL : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,(inner ℝ (actualRegularizedHilbertDirection (ε n) (u x)) (w x)-
      inner ℝ (actualHilbertDirection (u x)) (w x))^2 ∂μ) atTop (𝓝 0) := by
  have hDiff : ∀ n : ℕ,Integrable (fun x=>‖w x-w x‖^2) μ := by simp
  have hS : Tendsto (fun _ : ℕ=>∫ x,‖w x-w x‖^2 ∂μ) atTop (𝓝 0) := by simp
  apply actual_inner_projection_L2_continuity μ (fun n x=>actualRegularizedHilbertDirection (ε n) (u x))
    (fun x=>actualHilbertDirection (u x)) (fun _=>w) w
    (fun n x=>actual_regularized_Hilbert_direction_bound (ε n) (hε n) (u x))
    (fun x=>actual_Hilbert_direction_bound (u x))
    (fun n=>actual_regularized_Hilbert_direction_measurable μ u hum (ε n))
    (actual_Hilbert_direction_measurable μ u hum)
    (fun _=>hwm) hwm (fun _=>hw) hw hDiff hS
  filter_upwards [] with x
  right
  by_cases hz : u x=0
  · simp [hz,actualRegularizedHilbertDirection,actualHilbertDirection]
  · exact actual_regularized_Hilbert_direction_limit ε hεL (u x) hz

#print axioms actual_regularized_Hilbert_direction_measurable
#print axioms actual_Hilbert_norm_value_strong
#print axioms actual_Hilbert_regularized_value_L2
#print axioms actual_Hilbert_regularized_gradient_L2
end
end LiebFiniteSpinSewing
