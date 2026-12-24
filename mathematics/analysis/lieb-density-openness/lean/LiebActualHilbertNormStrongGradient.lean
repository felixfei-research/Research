import LiebActualHilbertNormDerivative

/-! Actual strong L² continuity of the Hilbert-norm derivative in the
Sobolev conventions and its regularized approximation. Locality on
the zero set is the only missing non-trivial node input. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_Hilbert_direction_measurable
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ : Measure X) (U : X→H) (hU : AEStronglyMeasurable U μ) :
    AEStronglyMeasurable (fun x=>actualHilbertDirection (U x)) μ := by
  have hN : AEMeasurable (fun x=>(‖U x‖:ℝ)⁻¹) μ := hU.norm.aemeasurable.inv
  exact hN.aestronglyMeasurable.smul hU

theorem actual_inner_projection_L2_continuity
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure X) (V : ℕ→X→H) (v : X→H)
    (W : ℕ→X→H) (w : X→H)
    (hV : ∀ n x,‖V n x‖≤1) (hv : ∀ x,‖v x‖≤1)
    (hVm : ∀ n,AEStronglyMeasurable (V n) μ) (hvm : AEStronglyMeasurable v μ)
    (hWm : ∀ n,AEStronglyMeasurable (W n) μ) (hwm : AEStronglyMeasurable w μ)
    (hWI : ∀ n,Integrable (fun x=>‖W n x‖^2) μ) (hwI : Integrable (fun x=>‖w x‖^2) μ)
    (hDiff : ∀ n,Integrable (fun x=>‖W n x-w x‖^2) μ)
    (hStrong : Tendsto (fun n=>∫ x,‖W n x-w x‖^2 ∂μ) atTop (𝓝 0))
    (hL : ∀ᵐ x ∂μ,w x=0 ∨ Tendsto (fun n=>V n x) atTop (𝓝 (v x))) :
    Tendsto (fun n=>∫ x,(inner ℝ (V n x) (W n x)-inner ℝ (v x) (w x))^2 ∂μ) atTop (𝓝 0) := by
  let A (n : ℕ) (x : X) := inner ℝ (V n x) (W n x-w x)
  let B (n : ℕ) (x : X) := inner ℝ (V n x-v x) (w x)
  have hA (n x) : (A n x)^2≤‖W n x-w x‖^2 := by
    have h := abs_real_inner_le_norm (V n x) (W n x-w x)
    have h1 := h.trans (mul_le_of_le_one_left (norm_nonneg _) (hV n x))
    have h2 := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h1
    simpa only [A,sq_abs] using h2
  have hB (n x) : (B n x)^2≤4*‖w x‖^2 := by
    have h := abs_real_inner_le_norm (V n x-v x) (w x)
    have hvd : ‖V n x-v x‖≤2 := (norm_sub_le _ _).trans (by linarith only [hV n x,hv x])
    have h1 := h.trans (mul_le_mul_of_nonneg_right hvd (norm_nonneg _))
    have h2 := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤2*‖w x‖)).mpr h1
    rw [sq_abs,mul_pow] at h2
    norm_num at h2
    exact h2
  have hAm (n) : AEStronglyMeasurable (A n) μ := (hVm n).inner ((hWm n).sub hwm)
  have hBm (n) : AEStronglyMeasurable (B n) μ := ((hVm n).sub hvm).inner hwm
  have hAI (n) : Integrable (fun x=>(A n x)^2) μ := by
    apply (hDiff n).mono' ((hAm n).pow 2)
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hA n x
  have hBI (n) : Integrable (fun x=>(B n x)^2) μ := by
    apply (hwI.const_mul 4).mono' ((hBm n).pow 2)
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hB n x
  have hAS : Tendsto (fun n=>∫ x,(A n x)^2 ∂μ) atTop (𝓝 0) :=
    squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) (fun n=>integral_mono (hAI n) (hDiff n) (hA n)) hStrong
  have hBL : ∀ᵐ x ∂μ,Tendsto (fun n=>(B n x)^2) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hL] with x hx
    rcases hx with h|h
    · simp [B,h]
    · have h0 := (h.sub (tendsto_const_nhds (x:=v x))).inner (tendsto_const_nhds (x:=w x)) (𝕜:=ℝ)
      simpa [B] using h0.pow 2
  have hBS : Tendsto (fun n=>∫ x,(B n x)^2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun x=>4*‖w x‖^2)
      (fun n=>(hBm n).pow 2) (hwI.const_mul 4)
      (fun n=>Filter.Eventually.of_forall fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact hB n x)
      hBL
    simpa only [integral_zero] using h
  have hEq (n x) : inner ℝ (V n x) (W n x)-inner ℝ (v x) (w x)=A n x+B n x := by
    simp only [A,B,inner_sub_left,inner_sub_right]
    ring
  have hAB (n x) : (A n x+B n x)^2≤2*(A n x)^2+2*(B n x)^2 := by
    nlinarith only [sq_nonneg (A n x-B n x)]
  have hCI (n) : Integrable (fun x=>(inner ℝ (V n x) (W n x)-inner ℝ (v x) (w x))^2) μ := by
    have hCMeas : AEStronglyMeasurable (fun x=>inner ℝ (V n x) (W n x)-inner ℝ (v x) (w x)) μ :=
      ((hVm n).inner (hWm n)).sub (hvm.inner hwm)
    apply (((hAI n).const_mul 2).add ((hBI n).const_mul 2)).mono' (hCMeas.pow 2)
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change (inner ℝ (V n x) (W n x)-inner ℝ (v x) (w x))^2≤2*(A n x)^2+2*(B n x)^2
    rw [hEq]
    exact hAB n x
  have hU (n) : (∫ x,(inner ℝ (V n x) (W n x)-inner ℝ (v x) (w x))^2 ∂μ)≤
      2*(∫ x,(A n x)^2 ∂μ)+2*(∫ x,(B n x)^2 ∂μ) := by
    have h := integral_mono (hCI n) (((hAI n).const_mul 2).add ((hBI n).const_mul 2))
      (fun x=>by rw [hEq];exact hAB n x)
    change (∫ x,(inner ℝ (V n x) (W n x)-inner ℝ (v x) (w x))^2 ∂μ)≤
      ∫ x,2*(A n x)^2+2*(B n x)^2 ∂μ at h
    rw [integral_add ((hAI n).const_mul 2) ((hBI n).const_mul 2),integral_const_mul,integral_const_mul] at h
    exact h
  have hS : Tendsto (fun n=>2*(∫ x,(A n x)^2 ∂μ)+2*(∫ x,(B n x)^2 ∂μ)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using ((tendsto_const_nhds (x:=(2:ℝ))).mul hAS).add
      ((tendsto_const_nhds (x:=(2:ℝ))).mul hBS)
  exact squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) hU hS

theorem actual_norm_gradient_L2_continuity
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure X) (U : ℕ→X→H) (u : X→H)
    (W : ℕ→X→H) (w : X→H)
    (hUm : ∀ n,AEStronglyMeasurable (U n) μ) (hum : AEStronglyMeasurable u μ)
    (hWm : ∀ n,AEStronglyMeasurable (W n) μ) (hwm : AEStronglyMeasurable w μ)
    (hW : ∀ n,Integrable (fun x=>‖W n x‖^2) μ) (hw : Integrable (fun x=>‖w x‖^2) μ)
    (hDiff : ∀ n,Integrable (fun x=>‖W n x-w x‖^2) μ)
    (hStrong : Tendsto (fun n=>∫ x,‖W n x-w x‖^2 ∂μ) atTop (𝓝 0))
    (hPoint : ∀ᵐ x ∂μ,Tendsto (fun n=>U n x) atTop (𝓝 (u x)))
    (hLocality : ∀ᵐ x ∂μ,u x=0→w x=0) :
    Tendsto (fun n=>∫ x,(inner ℝ (actualHilbertDirection (U n x)) (W n x)-
      inner ℝ (actualHilbertDirection (u x)) (w x))^2 ∂μ) atTop (𝓝 0) := by
  apply actual_inner_projection_L2_continuity μ
    (fun n x=>actualHilbertDirection (U n x)) (fun x=>actualHilbertDirection (u x)) W w
    (fun n x=>actual_Hilbert_direction_bound (U n x)) (fun x=>actual_Hilbert_direction_bound (u x))
    (fun n=>actual_Hilbert_direction_measurable μ (U n) (hUm n)) (actual_Hilbert_direction_measurable μ u hum)
    hWm hwm hW hw hDiff hStrong
  filter_upwards [hPoint,hLocality] with x hx hz
  by_cases hzero : u x=0
  · exact Or.inl (hz hzero)
  · exact Or.inr (actual_Hilbert_direction_tendsto (fun n=>U n x) (u x) hzero hx)

#print axioms actual_Hilbert_direction_measurable
#print axioms actual_inner_projection_L2_continuity
#print axioms actual_norm_gradient_L2_continuity
end
end LiebFiniteSpinSewing
