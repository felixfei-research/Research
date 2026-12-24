import IwaniecActualGaugeAngleEndpoint
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! For actual square-summable Fourier coefficient families, the bounded
centered derivative difference quotients imply a square-summable limit.
The literal sine multipliers are dominated by the frequencies, so
the convergence is strong, not merely weak compactness. -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace BigOperators Topology
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
variable {ι H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem actual_sin_over_step_abs_le (ω t : ℝ) :
    |Real.sin (ω*t)/t|≤|ω| := by
  by_cases ht : t=0
  · simp [ht]
  · rw [abs_div]
    apply (div_le_iff₀ (abs_pos.mpr ht)).mpr
    rw [←abs_mul]
    exact Real.abs_sin_le_abs

theorem actual_fourier_l2_bounded_difference_limit (ω : ι→ℝ) (a : ι→H)
    (ts : ℕ→ℝ) (ht0 : Tendsto ts atTop (𝓝 0)) (htn : ∀ n,ts n≠0)
    (F : ℕ→lp (fun _ : ι=>H) 2) (K : ℝ)
    (hF : ∀ n i,F n i=(Real.sin (ω i*ts n)/ts n) • a i)
    (hBound : ∀ n,‖F n‖≤K) :
    ∃ f : lp (fun _ : ι=>H) 2,(∀ i,f i=ω i • a i) ∧
      Tendsto F atTop (𝓝 f) := by
  let g (i : ι) := ω i • a i
  have hPt (i : ι) : Tendsto (fun n=>F n i) atTop (𝓝 (g i)) := by
    simp only [hF]
    exact (actual_sin_frequency_difference_limit (ω i) ts ht0 htn).smul tendsto_const_nhds
  have hPi : Tendsto (fun n i=>F n i) atTop (𝓝 g) := tendsto_pi_nhds.mpr hPt
  have hMem : Memℓp g 2 := by
    apply memℓp_gen' (C:=K ^ (2:ℝ≥0∞).toReal)
    intro s
    exact lp.sum_rpow_le_of_tendsto (p:=2) (by norm_num) (Eventually.of_forall hBound) hPi s
  let f : lp (fun _ : ι=>H) 2 := ⟨g,hMem⟩
  refine ⟨f,fun _=>rfl,?_⟩
  have hSum : Summable (fun i=>‖g i‖^2) := by
    have h := hMem.summable (p:=2) (by norm_num)
    exact_mod_cast h
  have hDom : ∀ n i,‖F n i-f i‖^2≤4*‖g i‖^2 := by
    intro n i
    have hf : ‖F n i‖≤‖g i‖ := by
      rw [hF]
      change ‖(Real.sin (ω i*ts n)/ts n) • a i‖≤‖ω i • a i‖
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (actual_sin_over_step_abs_le (ω i) (ts n)) (norm_nonneg _)
    have hv : ‖F n i-f i‖≤2*‖g i‖ := (norm_sub_le _ _).trans (by change ‖F n i‖+‖g i‖≤_;linarith)
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤2*‖g i‖)).mpr hv
    nlinarith only [hs]
  have hLim : Tendsto (fun n=>∑' i,‖F n i-f i‖^2) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (f:=fun n i=>‖F n i-f i‖^2) (g:=fun _ : ι=>(0:ℝ))
      (bound:=fun i=>4*‖g i‖^2) (hSum.mul_left 4)
      (fun i=>by
        have ht := ((hPt i).sub (tendsto_const_nhds (x:=g i))).norm.pow 2
        change Tendsto (fun n=>‖F n i-g i‖^2) atTop (𝓝 0)
        simpa using ht)
      (Eventually.of_forall (fun n i=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hDom n i))
    simpa using h
  have hNorm (n : ℕ) : ‖F n-f‖^2=∑' i,‖F n i-f i‖^2 := by
    have h := lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (F n-f)
    simp only [ENNReal.toReal_ofNat,lp.coeFn_sub,Pi.sub_apply] at h
    exact_mod_cast h
  have hSq : Tendsto (fun n=>‖F n-f‖^2) atTop (𝓝 0) := by simp_rw [hNorm]; exact hLim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (Real.continuous_sqrt.tendsto 0).comp hSq
  simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using h

#print axioms IwaniecMartin.actual_sin_over_step_abs_le
#print axioms IwaniecMartin.actual_fourier_l2_bounded_difference_limit
end IwaniecMartin
