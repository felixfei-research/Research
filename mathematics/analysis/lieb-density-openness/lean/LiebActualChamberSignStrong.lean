import LiebActualChamberSignRegularization

/-! Actual chamber sign removal: the product derivative's singular
piece converges to zero in L², dominated by the integrable wall quotient.
This proves the analytic gluing limit, rather than presupposing a trace
isometry on a black-box zero-trace subspace. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section
set_option maxHeartbeats 1200000

theorem actual_signed_multiplier_strong_L2
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (B : ℕ→X→ℝ) (b V : X→ℝ)
    (hB : ∀ n x,|B n x|≤1) (hb : ∀ x,|b x|≤1)
    (hBM : ∀ n,Measurable (B n)) (hbM : Measurable b) (hVM : Measurable V)
    (hVI : Integrable (fun x=>(V x)^2) μ)
    (hLim : ∀ᵐ x ∂μ,Tendsto (fun n=>B n x) atTop (𝓝 (b x))) :
    (∀ n,Integrable (fun x=>(B n x*V x)^2) μ) ∧
    Integrable (fun x=>(b x*V x)^2) μ ∧
    Tendsto (fun n=>∫ x,(B n x*V x-b x*V x)^2 ∂μ) atTop (𝓝 0) := by
  have hI (g : X→ℝ) (hg : ∀ x,|g x|≤1) (hgM : Measurable g) :
      Integrable (fun x=>(g x*V x)^2) μ := by
    apply hVI.mono' ((hgM.mul hVM).pow_const 2).aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow]
    have hs : (g x)^2≤1 := by simpa using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (hg x)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (sq_nonneg (V x))
  refine ⟨fun n=>hI (B n) (hB n) (hBM n),hI b hb hbM,?_⟩
  let F (n : ℕ) (x : X) := (B n x*V x-b x*V x)^2
  have hM (n) : AEStronglyMeasurable (F n) μ := (((hBM n).mul hVM).sub (hbM.mul hVM)).pow_const 2 |>.aestronglyMeasurable
  have hDom (n) : ∀ᵐ x ∂μ,‖F n x‖≤4*(V x)^2 := by
    filter_upwards [] with x
    unfold F
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sub_mul,mul_pow]
    have h := abs_sub (B n x) (b x)
    have hle : |B n x-b x|≤2 := by linarith only [h,hB n x,hb x]
    have hs := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤2)).mpr hle
    rw [sq_abs] at hs
    have hh := mul_le_mul_of_nonneg_right hs (sq_nonneg (V x))
    norm_num at hh
    exact hh
  have hP : ∀ᵐ x ∂μ,Tendsto (fun n=>F n x) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hLim] with x hx
    simpa [F] using ((hx.mul (tendsto_const_nhds (x:=V x))).sub (tendsto_const_nhds (x:=b x*V x))).pow 2
  have h := tendsto_integral_of_dominated_convergence (fun x=>4*(V x)^2)
    hM (hVI.const_mul _) hDom hP
  simpa only [F,integral_zero] using h

theorem actual_wall_sign_multiplier_L2
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (u V : X→ℝ) (hu : Measurable u) (hV : Measurable V)
    (hVI : Integrable (fun x=>(V x)^2) μ) (ε : ℕ→ℝ)
    (hε : ∀ n,0<ε n) (hεL : Tendsto ε atTop (𝓝 0)) :
    (∀ n,Integrable (fun x=>(regularizedWallSign (ε n) (u x)*V x)^2) μ) ∧
    Integrable (fun x=>(literalWallSign (u x)*V x)^2) μ ∧
    Tendsto (fun n=>∫ x,(regularizedWallSign (ε n) (u x)*V x-literalWallSign (u x)*V x)^2 ∂μ) atTop (𝓝 0) :=
  actual_signed_multiplier_strong_L2 μ (fun n x=>regularizedWallSign (ε n) (u x))
    (fun x=>literalWallSign (u x)) V
    (fun n x=>actual_regularized_wall_sign_bound (ε n) (u x) (hε n))
    (fun x=>actual_wall_sign_bound (u x))
    (fun n=>hu.div (Real.continuous_sqrt.measurable.comp ((hu.pow_const 2).add_const ((ε n)^2))))
    (hu.div (continuous_abs.measurable.comp hu)) hV hVI (Filter.Eventually.of_forall fun x=>actual_regularized_wall_sign_limit ε hεL (u x))

theorem actual_wall_sign_jet_L2
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (u V : X→ℝ)
    (hu : Measurable u) (hV : Measurable V)
    (hVI : Integrable (fun x=>(V x/u x)^2) μ)
    (hZero : ∀ᵐ x ∂μ,u x=0→V x=0)
    (ε : ℕ→ℝ) (hε : ∀ n,0<ε n) (hεL : Tendsto ε atTop (𝓝 0)) :
    (∀ n,Integrable (fun x=>(regularizedWallSignJet (ε n) (u x)*V x)^2) μ) ∧
    Tendsto (fun n=>∫ x,(regularizedWallSignJet (ε n) (u x)*V x)^2 ∂μ) atTop (𝓝 0) := by
  let F (n : ℕ) (x : X) := (regularizedWallSignJet (ε n) (u x)*V x)^2
  have hM (n) : AEStronglyMeasurable (F n) μ := by
    have hJ : Measurable (fun x=>regularizedWallSignJet (ε n) (u x)) :=
      measurable_const.div ((Real.continuous_sqrt.measurable.comp ((hu.pow_const 2).add_const ((ε n)^2))).pow_const 3)
    exact ((hJ.mul hV).pow_const 2).aestronglyMeasurable
  have hB (n) : ∀ᵐ x ∂μ,‖F n x‖≤(V x/u x)^2 := by
    filter_upwards [hZero] with x hx
    unfold F
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    by_cases h:u x=0
    · rw [hx h,mul_zero,zero_pow (by norm_num : (2:ℕ)≠0)]
      exact sq_nonneg _
    · have he : regularizedWallSignJet (ε n) (u x)*V x=
        (u x*regularizedWallSignJet (ε n) (u x))*(V x/u x) := by field_simp [h] <;> ring
      rw [he,mul_pow]
      have hh := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (actual_regularized_wall_jet_weight_bound (ε n) (u x) (hε n))
      rw [sq_abs,one_pow] at hh
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (sq_nonneg (V x/u x))
  have hP : ∀ᵐ x ∂μ,Tendsto (fun n=>F n x) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hZero] with x hx
    by_cases h:u x=0
    · simp [F,hx h]
    · simpa [F] using ((actual_regularized_wall_sign_jet_limit ε hεL (u x) h).mul (tendsto_const_nhds (x:=V x))).pow 2
  refine ⟨fun n=>hVI.mono' (hM n) (hB n),?_⟩
  have h := tendsto_integral_of_dominated_convergence (fun x=>(V x/u x)^2) hM hVI hB hP
  simpa only [F,integral_zero] using h

theorem actual_wall_sign_gradient_L2
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (u V W : X→ℝ) (c : ℝ)
    (hu : Measurable u) (hV : Measurable V) (hW : Measurable W)
    (hVI : Integrable (fun x=>(V x/u x)^2) μ) (hWI : Integrable (fun x=>(W x)^2) μ)
    (hZero : ∀ᵐ x ∂μ,u x=0→V x=0)
    (ε : ℕ→ℝ) (hε : ∀ n,0<ε n) (hεL : Tendsto ε atTop (𝓝 0)) :
    let G (n : ℕ) (x : X) := regularizedWallSign (ε n) (u x)*W x+c*regularizedWallSignJet (ε n) (u x)*V x
    let g (x : X) := literalWallSign (u x)*W x
    (∀ n,Integrable (fun x=>(G n x)^2) μ) ∧ Integrable (fun x=>(g x)^2) μ ∧
    Tendsto (fun n=>∫ x,(G n x-g x)^2 ∂μ) atTop (𝓝 0) := by
  dsimp only
  let P (n : ℕ) (x : X) := regularizedWallSign (ε n) (u x)*W x
  let p (x : X) := literalWallSign (u x)*W x
  let Q (n : ℕ) (x : X) := c*regularizedWallSignJet (ε n) (u x)*V x
  have hPM (n) : AEStronglyMeasurable (P n) μ :=
    ((hu.div (Real.continuous_sqrt.measurable.comp ((hu.pow_const 2).add_const ((ε n)^2)))).mul hW).aestronglyMeasurable
  have hpM : AEStronglyMeasurable p μ := ((hu.div (continuous_abs.measurable.comp hu)).mul hW).aestronglyMeasurable
  have hQM (n) : AEStronglyMeasurable (Q n) μ := by
    have hJ : Measurable (fun x=>regularizedWallSignJet (ε n) (u x)) :=
      measurable_const.div ((Real.continuous_sqrt.measurable.comp ((hu.pow_const 2).add_const ((ε n)^2))).pow_const 3)
    exact ((hJ.const_mul c).mul hV).aestronglyMeasurable
  obtain ⟨hPI,hpI,hPL⟩ := actual_wall_sign_multiplier_L2 μ u W hu hW hWI ε hε hεL
  obtain ⟨hQI,hQL⟩ := actual_wall_sign_jet_L2 μ u V hu hV hVI hZero ε hε hεL
  have hQ2I (n) : Integrable (fun x=>(Q n x)^2) μ := by
    have he (x) : (Q n x)^2=c^2*(regularizedWallSignJet (ε n) (u x)*V x)^2 := by unfold Q; ring
    simp_rw [he]
    exact (hQI n).const_mul _
  have hQ2L : Tendsto (fun n=>∫ x,(Q n x)^2 ∂μ) atTop (𝓝 0) := by
    have he (n x) : (Q n x)^2=c^2*(regularizedWallSignJet (ε n) (u x)*V x)^2 := by unfold Q; ring
    simp_rw [he,integral_const_mul]
    simpa only [mul_zero] using (tendsto_const_nhds (x:=c^2)).mul hQL
  have hGI (n) : Integrable (fun x=>(P n x+Q n x)^2) μ := by
    apply (((hPI n).const_mul 2).add ((hQ2I n).const_mul 2)).mono' (((hPM n).add (hQM n)).pow 2)
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change (P n x+Q n x)^2≤2*(P n x)^2+2*(Q n x)^2
    nlinarith only [sq_nonneg (P n x-Q n x)]
  have hStrong := actual_L2_addition_from_strong μ P Q p (fun _=>0)
    hPM hQM hpM aestronglyMeasurable_const
    (fun n=>by simpa only [Real.norm_eq_abs,sq_abs] using hPI n)
    (fun n=>by simpa only [Real.norm_eq_abs,sq_abs] using hQ2I n)
    (by simpa only [Real.norm_eq_abs,sq_abs] using hpI) (by simp)
    (by simpa only [Real.norm_eq_abs,sq_abs] using hPL)
    (by simpa only [sub_zero,Real.norm_eq_abs,sq_abs] using hQ2L)
  refine ⟨hGI,hpI,?_⟩
  simpa only [Real.norm_eq_abs,sq_abs,add_zero,P,Q,p] using hStrong

#print axioms actual_signed_multiplier_strong_L2
#print axioms actual_wall_sign_multiplier_L2
#print axioms actual_wall_sign_jet_L2
#print axioms actual_wall_sign_gradient_L2
end
end LiebFiniteSpinSewing
