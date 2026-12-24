import LiebActualConsMassIntegration

/-! Literal strong L² convergence of the residual gradient, combining
the two pointwise cases and the prescribed δ= min(1/2,√E), with
actual zero gradients on nodes and a genuine weighted DCT argument. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_residual_gradient_L2_vanishes
    {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure X) (E : ℕ→ℝ) (hE : ∀ n,0<E n)
    (hlim : Tendsto E atTop (𝓝 0))
    (r s : ℕ→X→ℝ) (v : X→ℝ)
    (R S : ℕ→X→G) (W : X→G) (B : ℕ→X→G)
    (hr : ∀ n x,0≤r n x) (hs : ∀ n x,0≤s n x)
    (hv : ∀ x,0≤v x)
    (hMeasR : ∀ n,Measurable (r n)) (hMeasS : ∀ n,Measurable (s n))
    (hPoint : ∀ᵐ x ∂μ,Tendsto (fun n=>r n x) atTop (𝓝 (v x)) ∧
      Tendsto (fun n=>s n x) atTop (𝓝 (v x)))
    (hLocality : ∀ᵐ x ∂μ,v x=0→W x=0)
    (hW : AEStronglyMeasurable W μ) (hR : ∀ n,AEStronglyMeasurable (R n) μ)
    (hWI : Integrable (fun x=>‖W x‖^2) μ)
    (hRI : ∀ n,Integrable (fun x=>‖R n x‖^2) μ)
    (hRDiffI : ∀ n,Integrable (fun x=>‖R n x-W x‖^2) μ)
    (hRStrong : Tendsto (fun n=>∫ x,‖R n x-W x‖^2 ∂μ) atTop (𝓝 0))
    (hSI : ∀ n,Integrable (fun x=>‖S n x‖^2) μ)
    (C : ℝ) (hSBound : ∀ n,(∫ x,‖S n x‖^2 ∂μ)≤C)
    (hRSI : ∀ n,Integrable (fun x=>‖S n x-R n x‖^2) μ)
    (hRSE : ∀ n,(∫ x,‖S n x-R n x‖^2 ∂μ)≤(E n)^2)
    (hBI : ∀ n,Integrable (fun x=>‖B n x‖^2) μ)
    (hBranch : ∀ n,∀ᵐ x ∂μ,
      let δ := min (1/2:ℝ) (Real.sqrt (E n))
      let b := slackB δ (r n x) (s n x)
      let c := slackC δ
      (s n x≤r n x→B n x=δ • S n x) ∧
      (r n x<s n x→B n x=(s n x/b) • (S n x-R n x)+
        ((s n x-c^2*r n x)/b) • R n x)) :
    Tendsto (fun n=>∫ x,‖B n x‖^2 ∂μ) atTop (𝓝 0) := by
  let δ (n : ℕ) := min (1/2:ℝ) (Real.sqrt (E n))
  let a (n : ℕ) (x : X) := slackResidualGradientCoefficient (δ n) (r n x) (s n x)
  have hRates := actual_slack_scale_rates E hE hlim
  have hd (n) : 0<δ n := (hRates.1 n).1
  have hd₁ (n) : δ n≤1 := (hRates.1 n).2.1.trans (by norm_num)
  have hδlim : Tendsto δ atTop (𝓝 0) := hRates.2.1
  have hEδ : Tendsto (fun n=>E n/δ n) atTop (𝓝 0) := hRates.2.2.2.1
  have hA01 (n x) : 0≤a n x ∧ a n x≤1 :=
    actual_residual_gradient_coefficient_bounds _ _ _ (hd n).le
  have hAm (n) : AEStronglyMeasurable (a n) μ := by
    apply Measurable.aestronglyMeasurable
    have hset : MeasurableSet {x | 0<s n x ∧ r n x<s n x} :=
      (measurableSet_lt measurable_const (hMeasS n)).inter (measurableSet_lt (hMeasR n) (hMeasS n))
    have hval : Measurable (fun x=>min 1 (Real.sqrt ((s n x-r n x)/s n x)+δ n)) :=
      measurable_const.min ((Real.continuous_sqrt.measurable.comp (((hMeasS n).sub (hMeasR n)).div (hMeasS n))).add measurable_const)
    exact hval.ite hset measurable_const
  have hATheta : ∀ᵐ x ∂μ,W x=0 ∨ Tendsto (fun n=>a n x) atTop (𝓝 0) := by
    filter_upwards [hPoint,hLocality] with x hx hzero
    by_cases hz : v x=0
    · exact Or.inl (hzero hz)
    · exact Or.inr (actual_residual_gradient_coefficient_tends_zero δ (fun n=>r n x) (fun n=>s n x)
        (v x) (lt_of_le_of_ne (hv x) (Ne.symm hz)) (fun n=>(hd n).le) hδlim hx.1 hx.2)
  have hAIntegral := actual_weighted_gradient_vanishes_by_locality μ a W R hAm hW hR hA01
    hATheta hWI hRI hRDiffI hRStrong
  have hAI (n) : Integrable (fun x=>(a n x*‖R n x‖)^2) μ := by
    apply (hRI n).mono' (by simpa only [Pi.mul_apply,Pi.pow_apply] using ((hAm n).mul (hR n).norm).pow 2)
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (mul_nonneg (hA01 n x).1 (norm_nonneg _)) (norm_nonneg _)).mpr
      (mul_le_of_le_one_left (norm_nonneg _) (hA01 n x).2)
  have hEstimate (n) : ∀ᵐ x ∂μ,‖B n x‖^2≤
      δ n^2*‖S n x‖^2+2*((δ n)⁻¹)^2*‖S n x-R n x‖^2+2*(a n x*‖R n x‖)^2 := by
    filter_upwards [hBranch n] with x hx
    have h0 := (hd n).le
    by_cases hle : s n x≤r n x
    · rw [hx.1 hle,norm_smul,Real.norm_eq_abs,abs_of_nonneg h0,mul_pow]
      have h1 : 0≤2*((δ n)⁻¹)^2*‖S n x-R n x‖^2 := by positivity
      have h2 : 0≤2*(a n x*‖R n x‖)^2 := by positivity
      linarith only [h1,h2]
    · have hlt : r n x<s n x := lt_of_not_ge hle
      have hpos := (hr n x).trans_lt hlt
      rw [hx.2 hlt]
      have h := actual_slack_B_gradient_norm_bound (δ n) (r n x) (s n x) (hd n) (hd₁ n)
        (hr n x) hlt (R n x) (S n x)
      have ha : a n x=min 1 (Real.sqrt ((s n x-r n x)/s n x)+δ n) := by
        simp [a,slackResidualGradientCoefficient,hpos,hlt]
      rw [←ha] at h
      have hh := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (div_nonneg (norm_nonneg _) h0)
        (mul_nonneg (hA01 n x).1 (norm_nonneg _)))).mpr h
      rw [div_eq_mul_inv _ (δ n)] at hh
      have hp := sq_nonneg (‖S n x-R n x‖*(δ n)⁻¹-a n x*‖R n x‖)
      have hδS : 0≤δ n^2*‖S n x‖^2 := by positivity
      nlinarith only [hh,hp,hδS]
  have hIntegral (n) : (∫ x,‖B n x‖^2 ∂μ)≤
      δ n^2*(∫ x,‖S n x‖^2 ∂μ)+2*((δ n)⁻¹)^2*(∫ x,‖S n x-R n x‖^2 ∂μ)+
        2*(∫ x,(a n x*‖R n x‖)^2 ∂μ) := by
    have hI1 : Integrable (fun x=>δ n^2*‖S n x‖^2) μ := (hSI n).const_mul _
    have hI2 : Integrable (fun x=>2*((δ n)⁻¹)^2*‖S n x-R n x‖^2) μ := (hRSI n).const_mul _
    have hI3 : Integrable (fun x=>2*(a n x*‖R n x‖)^2) μ := (hAI n).const_mul _
    have h := integral_mono_ae (hBI n) ((hI1.add hI2).add hI3) (hEstimate n)
    change (∫ x,‖B n x‖^2 ∂μ)≤∫ x,δ n^2*‖S n x‖^2+2*((δ n)⁻¹)^2*‖S n x-R n x‖^2+2*(a n x*‖R n x‖)^2 ∂μ at h
    have hI12 : Integrable (fun x=>δ n^2*‖S n x‖^2+2*((δ n)⁻¹)^2*‖S n x-R n x‖^2) μ := hI1.add hI2
    rw [integral_add hI12 hI3,integral_add hI1 hI2,integral_const_mul,integral_const_mul,integral_const_mul] at h
    exact h
  have hU (n) : (∫ x,‖B n x‖^2 ∂μ)≤δ n^2*C+2*(E n/δ n)^2+
      2*(∫ x,(a n x*‖R n x‖)^2 ∂μ) := by
    have hh := hIntegral n
    have h1 := mul_le_mul_of_nonneg_left (hSBound n) (sq_nonneg (δ n))
    have h2 := mul_le_mul_of_nonneg_left (hRSE n) (by positivity : 0≤2*((δ n)⁻¹)^2)
    rw [div_pow,div_eq_mul_inv,←inv_pow]
    nlinarith only [hh,h1,h2]
  have hTop : Tendsto (fun n=>δ n^2*C+2*(E n/δ n)^2+
    2*(∫ x,(a n x*‖R n x‖)^2 ∂μ)) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2:ℕ)≠0),zero_mul,mul_zero,add_zero] using
      (((hδlim.pow 2).mul (tendsto_const_nhds (x:=C))).add
        ((tendsto_const_nhds (x:=(2:ℝ))).mul (hEδ.pow 2))).add
        ((tendsto_const_nhds (x:=(2:ℝ))).mul hAIntegral)
  exact squeeze_zero (fun n=>integral_nonneg fun x=>sq_nonneg _) hU hTop

#print axioms actual_residual_gradient_L2_vanishes
end
end LiebFiniteSpinSewing
