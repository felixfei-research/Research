import GranularCooling

open Filter Set MeasureTheory
open scoped Topology
namespace GranularLocal

noncomputable def moment (p : ℕ) (f : Vel→ℝ) : ℝ := ∫ v, f v*‖v‖^p

theorem moment_dilate {R : ℝ} (hR : 0<R) (η : Vel→ℝ) (p : ℕ) :
    moment p (dilate R η)=R^p*moment p η := by
  unfold moment
  rw [dilate_integral R hR,← integral_const_mul]
  congr 1
  funext v
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR,mul_pow]
  ring

theorem moment_zero (f : Vel→ℝ) : moment 0 f = ∫ v, f v := by simp [moment]

theorem density_integrable {f : Vel→ℝ} (hf : ThirdMomentProfile f) : Integrable f volume := by
  refine hf.third.mono' hf.meas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  nth_rw 1 [← mul_one |f x|]
  exact mul_le_mul_of_nonneg_left (show 1≤weight3 x by unfold weight3; linarith [show 0≤‖x‖^3 by positivity]) (abs_nonneg _)

theorem moment_integrable {f : Vel→ℝ} (hf : ThirdMomentProfile f) {p : ℕ} (hp : p≤3) :
    Integrable (fun v => f v*‖v‖^p) volume := by
  refine hf.third.mono' (by have := hf.meas; fun_prop) (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (norm_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold weight3
  by_cases h : ‖v‖≤1
  · exact (pow_le_one₀ (norm_nonneg _) h).trans (by linarith [show 0≤‖v‖^3 by positivity])
  · exact (pow_le_pow_right₀ (le_of_not_ge h) hp).trans (by linarith)

theorem moment_add {f g : Vel→ℝ} (hf : ThirdMomentProfile f) (hg : ThirdMomentProfile g)
    {p : ℕ} (hp : p≤3) : moment p (f+g)=moment p f+moment p g := by
  unfold moment
  simp only [Pi.add_apply,add_mul]
  rw [integral_add (moment_integrable hf hp) (moment_integrable hg hp)]

theorem moment_smul (f : Vel→ℝ) (a : ℝ) (p : ℕ) : moment p (a•f)=a*moment p f := by
  unfold moment
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

noncomputable def compensationOne (δ E₀ E₁ Er : ℝ) := -δ*(Er-E₀)/(E₁-E₀)
noncomputable def compensationZero (δ E₀ E₁ Er : ℝ) := -δ-compensationOne δ E₀ E₁ Er

theorem compensation_laws {δ E₀ E₁ Er : ℝ} (hE : E₀<E₁) :
    compensationZero δ E₀ E₁ Er+compensationOne δ E₀ E₁ Er=-δ ∧
    E₀*compensationZero δ E₀ E₁ Er+E₁*compensationOne δ E₀ E₁ Er=-δ*Er := by
  unfold compensationZero compensationOne
  constructor
  · ring
  · field_simp [show E₁-E₀≠0 by linarith]
    ring

noncomputable def γ₀ (ρ₀ ρ₁ η : Vel→ℝ) (R M : ℝ) :=
  compensationZero (M/R^3) (moment 2 ρ₀) (moment 2 ρ₁) (R^2*moment 2 η)
noncomputable def γ₁ (ρ₀ ρ₁ η : Vel→ℝ) (R M : ℝ) :=
  compensationOne (M/R^3) (moment 2 ρ₀) (moment 2 ρ₁) (R^2*moment 2 η)

noncomputable def repairedTrial (f ρ₀ ρ₁ η : Vel→ℝ) (R M : ℝ) :=
  trial f ρ₀ ρ₁ η (γ₀ ρ₀ ρ₁ η R M) (γ₁ ρ₀ ρ₁ η R M) R M

theorem repairedTrial_moments {f ρ₀ ρ₁ η : Vel→ℝ} (hf : ThirdMomentProfile f)
    (h₀ : ThirdMomentProfile ρ₀) (h₁ : ThirdMomentProfile ρ₁) (hη : ThirdMomentProfile η)
    (hm₀ : moment 0 ρ₀=1) (hm₁ : moment 0 ρ₁=1) (hmη : moment 0 η=1)
    (hE : moment 2 ρ₀<moment 2 ρ₁) (R M : ℝ) (hR : 0<R) :
    moment 0 (repairedTrial f ρ₀ ρ₁ η R M)=moment 0 f ∧
    moment 2 (repairedTrial f ρ₀ ρ₁ η R M)=moment 2 f := by
  let l₀ := γ₀ ρ₀ ρ₁ η R M
  let l₁ := γ₁ ρ₀ ρ₁ η R M
  have hh (p : ℕ) (hp : p≤3) :
      moment p (repairedTrial f ρ₀ ρ₁ η R M)=
       moment p f+l₀*moment p ρ₀+l₁*moment p ρ₁+(M/R^3)*R^p*moment p η := by
    change moment p (core f ρ₀ ρ₁ l₀ l₁+(M/R^3) • dilate R η)=_
    rw [moment_add (core_third hf h₀ h₁ l₀ l₁) ((hη.dilate R hR).smul _) hp]
    unfold core
    rw [moment_add (hf.add (h₀.smul l₀)) (h₁.smul l₁) hp,
      moment_add hf (h₀.smul l₀) hp,moment_smul,moment_smul,moment_smul,moment_dilate hR]
    ring
  have hl := compensation_laws (δ:=M/R^3) (Er:=R^2*moment 2 η) hE
  change l₀+l₁=-(M/R^3) ∧ moment 2 ρ₀*l₀+moment 2 ρ₁*l₁=-(M/R^3)*(R^2*moment 2 η) at hl
  constructor
  · rw [hh 0 (by decide),hm₀,hm₁,hmη,pow_zero]
    linarith only [hl.1]
  · rw [hh 2 (by decide)]
    nlinarith only [hl.2]

theorem repair_coefficients_vanish (ρ₀ ρ₁ η : Vel→ℝ) (M : ℝ)
    (R : ℕ→ℝ) (hR : ∀ j,0<R j) (hRt : Tendsto R atTop atTop) :
    Tendsto (fun j => γ₀ ρ₀ ρ₁ η (R j) M) atTop (𝓝 0) ∧
    Tendsto (fun j => γ₁ ρ₀ ρ₁ η (R j) M) atTop (𝓝 0) := by
  have hI := tendsto_inv_atTop_zero.comp hRt
  have he (j) : γ₁ ρ₀ ρ₁ η (R j) M =
      (-M*((R j)⁻¹*moment 2 η-((R j)⁻¹)^3*moment 2 ρ₀))/(moment 2 ρ₁-moment 2 ρ₀) := by
    unfold γ₁ compensationOne
    congr 1
    field_simp [(hR j).ne']
  have h₁ : Tendsto (fun j => γ₁ ρ₀ ρ₁ η (R j) M) atTop (𝓝 0) := by
    simp_rw [he]
    simpa [Function.comp_def] using
      (((hI.mul_const (moment 2 η)).sub ((hI.pow 3).mul_const (moment 2 ρ₀))).const_mul (-M)).div_const
        (moment 2 ρ₁-moment 2 ρ₀)
  refine ⟨?_,h₁⟩
  unfold γ₀ compensationZero
  change Tendsto (fun j => -(M/(R j)^3)-γ₁ ρ₀ ρ₁ η (R j) M) atTop (𝓝 0)
  simpa [div_eq_mul_inv,inv_pow,Function.comp_def] using (((hI.pow 3).const_mul M).neg.sub h₁)

end GranularLocal
