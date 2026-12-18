import CaflischEnergy
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace CaflischStokes
variable {Ω : Type*} [MeasurableSpace Ω]

theorem mean_optimal_second_moment (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V : Ω → ℝ) (hv : MemLp V 2 μ) (c : ℝ) :
    variance V μ ≤ ∫ x, (V x-c)^2 ∂μ := by
  let m := ∫ x,V x ∂μ
  have hmean : (∫ x,V x-m ∂μ) = 0 := by
    rw [integral_sub (hv.integrable (by norm_num)) (integrable_const m),integral_const]
    simp [m,measureReal_univ_eq_one]
  have hVc : Integrable (fun x => V x-m) μ :=
    (hv.integrable (by norm_num)).sub (integrable_const m)
  have hVs : Integrable (fun x => (V x-m)^2) μ :=
    (hv.sub (memLp_const m)).integrable_sq
  rw [variance_eq_integral hv.aemeasurable]
  change (∫ x,(V x-m)^2 ∂μ) ≤ _
  simp_rw [show ∀ x : Ω, (V x-c)^2 = (V x-m)^2 + (2*(m-c))*(V x-m) + (m-c)^2 by intro; ring]
  have hassoc := integral_add' (hVs.add (hVc.const_mul (2*(m-c))))
    (integrable_const ((m-c)^2) (μ := μ))
  have hadd := integral_add' hVs (hVc.const_mul (2*(m-c)))
  simp only [Pi.add_apply] at hassoc hadd
  rw [hassoc,hadd,integral_const_mul,hmean,integral_const]
  simp [measureReal_univ_eq_one,sq_nonneg]

theorem physical_backflow_variance (μ : Measure Ω) [IsProbabilityMeasure μ]
    (θ V : Ω → ℝ) (hθm : AEStronglyMeasurable θ μ)
    (hθ : ∀ᵐ x ∂μ, 0 ≤ θ x ∧ θ x ≤ 1)
    (hV : MemLp V 2 μ) :
    variance (fun x => θ x*V x) μ ≤ 2*variance V μ + 2*(∫ x,V x ∂μ)^2 := by
  let c := ∫ x,V x ∂μ
  let W (x) := θ x*V x
  have hW : MemLp W 2 μ := by
    refine hV.of_le (hθm.mul hV.aestronglyMeasurable) ?_
    filter_upwards [hθ] with x hx
    simp only [W,Real.norm_eq_abs,abs_mul,abs_of_nonneg hx.1]
    simpa using mul_le_mul_of_nonneg_right hx.2 (abs_nonneg (V x))
  have hVc : Integrable (fun x => (V x-c)^2) μ := (hV.sub (memLp_const c)).integrable_sq
  have hWc : Integrable (fun x => (W x-c)^2) μ := (hW.sub (memLp_const c)).integrable_sq
  refine (mean_optimal_second_moment μ W hW c).trans ?_
  rw [variance_eq_integral hV.aemeasurable]
  change (∫ x,(W x-c)^2 ∂μ) ≤ 2*(∫ x,(V x-c)^2 ∂μ)+2*c^2
  have hadd := integral_add' (hVc.const_mul 2) (integrable_const (2*c^2) (μ := μ))
  simp only [Pi.add_apply] at hadd
  rw [← integral_const_mul,← show (∫ x : Ω, 2*c^2 ∂μ) = 2*c^2 by simp]
  rw [← hadd]
  refine integral_mono_ae hWc ((hVc.const_mul 2).add (integrable_const (2*c^2))) ?_
  filter_upwards [hθ] with x hx
  have h₁ : (θ x*(V x-c))^2 ≤ (V x-c)^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)])
  have h₂ : ((θ x-1)*c)^2 ≤ c^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)])
  have heq : W x-c = θ x*(V x-c)+(θ x-1)*c := by dsimp [W]; ring
  rw [heq]
  nlinarith only [h₁,h₂,sq_nonneg (θ x*(V x-c)-(θ x-1)*c)]

theorem palm_dominated_variance (palm uniform : Measure Ω)
    [IsProbabilityMeasure palm] [IsProbabilityMeasure uniform]
    (V : Ω → ℝ) (hP : MemLp V 2 palm) (hU : MemLp V 2 uniform)
    {C : ℝ} (hC : 0 ≤ C) (hdom : palm ≤ ENNReal.ofReal C • uniform) :
    variance V palm ≤ C*variance V uniform := by
  let c := ∫ x,V x ∂uniform
  let f (x) := (V x-c)^2
  have hi : Integrable f uniform := (hU.sub (memLp_const c)).integrable_sq
  have hS : Integrable f (ENNReal.ofReal C • uniform) := hi.smul_measure ENNReal.ofReal_ne_top
  have hcmp := integral_mono_measure hdom (Eventually.of_forall fun x => sq_nonneg (V x-c)) hS
  refine (mean_optimal_second_moment palm V hP c).trans ?_
  change (∫ x,f x ∂palm) ≤ _
  rw [show variance V uniform = ∫ x,f x ∂uniform from variance_eq_integral hU.aemeasurable]
  simpa [integral_smul_measure,ENNReal.toReal_ofReal hC,smul_eq_mul] using hcmp

end CaflischStokes
