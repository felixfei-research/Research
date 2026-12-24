import LiebActualResidualComponents

/-! The actual integrated residual estimate for b and the small-slack
choice δ=min(1/2,√E). This makes the filler scale ℓ=E^(1/4) affordable. -/

open Set MeasureTheory
open scoped BigOperators Topology

namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_slack_B_integrated_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (r s : X→ℝ) (δ N : ℝ) (hδ : 0≤δ) (hδ₁ : δ≤1)
    (hr : ∀ x,0≤r x) (hs : ∀ x,0≤s x)
    (hRm : Measurable r) (hSm : Measurable s)
    (hR₂ : MemLp r 2 μ) (hS₂ : MemLp s 2 μ)
    (hMass : (∫ x,(s x)^2 ∂μ)=N) :
    Integrable (fun x=>(slackB δ (r x) (s x))^2) μ ∧
    (∫ x,(slackB δ (r x) (s x))^2 ∂μ)≤
      δ^2*N+2*Real.sqrt N*Real.sqrt (∫ x,(s x-r x)^2 ∂μ) := by
  let b (x : X) := slackB δ (r x) (s x)
  let D (x : X) := |s x-r x|
  have hDm : Measurable D := by
    simpa only [D,Real.norm_eq_abs] using (hSm.sub hRm).norm
  have hD₂ : MemLp D 2 μ := by
    simpa only [D,Real.norm_eq_abs,Pi.sub_apply] using (hS₂.sub hR₂).norm
  have hBMeas : Measurable b := by
    have hh : Measurable (fun x=>(s x)^2-(slackC δ)^2*(min (r x) (s x))^2) :=
      (hSm.pow_const 2).sub (measurable_const.mul ((hRm.min hSm).pow_const 2))
    exact Real.continuous_sqrt.measurable.comp hh
  have hSI : Integrable (fun x=>(s x)^2) μ := by
    simpa only [pow_two,Pi.mul_apply] using hS₂.integrable_mul hS₂
  have hDI : Integrable (fun x=>s x*D x) μ := by
    simpa only [Pi.mul_apply] using hS₂.integrable_mul hD₂
  have hBI : Integrable (fun x=>(b x)^2) μ := by
    apply hSI.mono' (hBMeas.pow_const 2).aestronglyMeasurable
    filter_upwards [] with x
    have h := actual_slack_partition_bounds δ (r x) (s x) hδ hδ₁ (hr x) (hs x)
    have hb : 0≤b x := Real.sqrt_nonneg _
    have hk : b x≤s x := h.2.2.2.2.2.2.2.1
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ hb (hs x)).mpr hk
  have hI : (∫ x,(b x)^2 ∂μ)≤∫ x,δ^2*(s x)^2+2*(s x*D x) ∂μ := by
    apply integral_mono hBI ((hSI.const_mul (δ^2)).add (hDI.const_mul 2))
    intro x
    have h := actual_slack_B_mass_upper δ (r x) (s x) hδ hδ₁ (hr x) (hs x)
    dsimp [b,D]
    linarith only [h]
  rw [integral_add (hSI.const_mul (δ^2)) (hDI.const_mul 2),integral_const_mul,integral_const_mul,hMass] at hI
  have hS₂' : MemLp s (ENNReal.ofReal 2) μ := by simpa using hS₂
  have hD₂' : MemLp D (ENNReal.ofReal 2) μ := by simpa using hD₂
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hs) (Filter.Eventually.of_forall fun x=>abs_nonneg (s x-r x)) hS₂' hD₂'
  have hCSS : (∫ x,s x*D x ∂μ)≤Real.sqrt N*Real.sqrt (∫ x,(s x-r x)^2 ∂μ) := by
    simp only [Real.rpow_two,←Real.sqrt_eq_rpow,hMass,D,sq_abs] at hCS
    exact hCS
  exact ⟨hBI,by linarith only [hI,hCSS]⟩

theorem actual_slack_mass_rate_from_E
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (r s : X→ℝ) (E N : ℝ) (hE : 0≤E) (hN : 0≤N)
    (hr : ∀ x,0≤r x) (hs : ∀ x,0≤s x)
    (hRm : Measurable r) (hSm : Measurable s)
    (hR₂ : MemLp r 2 μ) (hS₂ : MemLp s 2 μ)
    (hMass : (∫ x,(s x)^2 ∂μ)=N)
    (hClose : Real.sqrt (∫ x,(s x-r x)^2 ∂μ)≤E) :
    let δ := min (1/2:ℝ) (Real.sqrt E)
    (∫ x,(slackB δ (r x) (s x))^2 ∂μ)≤(N+2*Real.sqrt N)*E := by
  let δ := min (1/2:ℝ) (Real.sqrt E)
  have hδ : 0≤δ := le_min (by norm_num) (Real.sqrt_nonneg _)
  have hδ₁ : δ≤1 := (min_le_left _ _).trans (by norm_num)
  have hδE : δ^2≤E := by
    have h := (sq_le_sq₀ hδ (Real.sqrt_nonneg _)).mpr (min_le_right (1/2:ℝ) (Real.sqrt E))
    rwa [Real.sq_sqrt hE] at h
  have h := (actual_slack_B_integrated_bound μ r s δ N hδ hδ₁ hr hs hRm hSm hR₂ hS₂ hMass).2
  have h1 := mul_le_mul_of_nonneg_right hδE hN
  have h2 := mul_le_mul_of_nonneg_left hClose (by positivity : 0≤2*Real.sqrt N)
  dsimp only
  linarith only [h,h1,h2,show (N+2*Real.sqrt N)*E=N*E+(2*Real.sqrt N)*E by ring]

#print axioms actual_slack_B_integrated_bound
#print axioms actual_slack_mass_rate_from_E

end
end LiebFiniteSpinSewing
