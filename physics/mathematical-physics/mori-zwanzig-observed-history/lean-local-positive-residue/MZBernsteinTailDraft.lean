import MZBernsteinLogDraft
import MZBernsteinChainDraft
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Set Filter MeasureTheory
open scoped unitInterval Topology BigOperators

namespace MZResidue.Bernstein
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

noncomputable def reducedKernel (β : ℝ) (n : ℕ) (T : ℝ → B) (t : ℝ) : B :=
  ∑ j : Fin (n+1), impulse β n j t • T (bernstein.z j)

theorem reducedKernel_eq (β : ℝ) (n : ℕ) (T : ℝ → B) (t : ℝ) (hβ : 0≤β) (ht : 0≤t) :
    let x : I := ⟨Real.exp (-β*t),Real.exp_nonneg _,Real.exp_le_one_iff.mpr (by nlinarith)⟩
    reducedKernel β n T t = (x:ℝ) • approximation n T x := by
  dsimp only
  let x : I := ⟨Real.exp (-β*t),Real.exp_nonneg _,Real.exp_le_one_iff.mpr (by nlinarith)⟩
  change reducedKernel β n T t = (x:ℝ) • approximation n T x
  rw [reducedKernel,approximation,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul,bernstein_apply]
  rfl

private theorem unscale_at_exp (β : ℝ) (g : ℝ → B) (t : ℝ) (hβ : 0<β) :
    Real.exp (-β*t) • logScale β 1 g (Real.exp (-β*t)) = g t := by
  rw [logScale,if_pos (Real.exp_pos _),pow_one,Real.log_exp,smul_smul,
    mul_inv_cancel₀ (Real.exp_ne_zero _),one_smul]
  have he : -β⁻¹ * (-β*t)=t := by field_simp
  rw [he]

private theorem weighted_pointwise (β α : ℝ) (n : ℕ) (g : ℝ → B) (H : ℝ)
    (hβ : 0<β)
    (hBer : ∀ x : I, ‖approximation n (logScale β 1 g) x-logScale β 1 g x‖≤H/(2*n)*(x:ℝ)*(1-x))
    (t : ℝ) (ht : 0≤t) :
    ‖Real.exp (α*t) • (g t-reducedKernel β n (logScale β 1 g) t)‖ ≤
      H/(2*n)*(Real.exp (-(2*β-α)*t)-Real.exp (-(3*β-α)*t)) := by
  let x : I := ⟨Real.exp (-β*t),Real.exp_nonneg _,Real.exp_le_one_iff.mpr (by nlinarith)⟩
  have hk : reducedKernel β n (logScale β 1 g) t =
      (x:ℝ) • approximation n (logScale β 1 g) x := reducedKernel_eq _ _ _ _ hβ.le ht
  have hg : (x:ℝ) • logScale β 1 g x = g t := unscale_at_exp β g t hβ
  rw [hk,←hg,←smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),abs_of_nonneg x.property.1,norm_sub_rev]
  calc
    _ ≤ Real.exp (α*t)*((x:ℝ)*(H/(2*n)*(x:ℝ)*(1-x))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hBer x) x.property.1) (Real.exp_nonneg _)
    _ = _ := by
      change Real.exp (α*t)*(Real.exp (-β*t)*(H/(2*n)*Real.exp (-β*t)*(1-Real.exp (-β*t)))) = _
      rw [show -(2*β-α)*t=α*t+ -β*t+ -β*t by ring,
        show -(3*β-α)*t=α*t+ -β*t+ -β*t+ -β*t by ring]
      simp only [Real.exp_add]
      ring

/-- The actual fast-polynomial approximation has the exact (M.16) weighted
error before multiplication by the observed half-line L¹ norm. -/
theorem bernstein_weighted_L1_error (β α a F₀ F₁ F₂ : ℝ) (n : ℕ) (hn : n ≠ 0)
    (g g₁ g₂ : ℝ → B) (hβ : 0<β) (hmargin : 3*β<a) (hα : α<β)
    (hF₀ : 0≤F₀) (hF₁ : 0≤F₁) (hF₂ : 0≤F₂)
    (hd : ∀ t, HasDerivAt g (g₁ t) t) (hd₁ : ∀ t, HasDerivAt g₁ (g₂ t) t)
    (h₀ : ∀ t≥0, ‖g t‖≤F₀*Real.exp (-a*t))
    (h₁ : ∀ t≥0, ‖g₁ t‖≤F₁*Real.exp (-a*t))
    (h₂ : ∀ t≥0, ‖g₂ t‖≤F₂*Real.exp (-a*t)) :
    let e := fun t => Real.exp (α*t) • (g t-reducedKernel β n (logScale β 1 g) t)
    let H := 2*F₀+3*F₁/β+F₂/β^2
    IntegrableOn (fun t => ‖e t‖) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0,‖e t‖)≤H/(2*n)*((2*β-α)⁻¹-(3*β-α)⁻¹) := by
  intro e H
  let m : ℝ → ℝ := fun t => H/(2*n)*(Real.exp (-(2*β-α)*t)-Real.exp (-(3*β-α)*t))
  obtain ⟨T₁,T₂,hT,hT₁,hT₂⟩ :=
    log_scale_second_derivative β a F₀ F₁ F₂ g g₁ g₂ hβ hmargin hF₀ hF₁ hF₂ hd hd₁ h₀ h₁ h₂
  have hBer (x:I) := exact_bernstein_error n hn (logScale β 1 g) T₁ T₂ H hT hT₁ hT₂ x
  have he (t : ℝ) (ht : 0≤t) : ‖e t‖≤m t := weighted_pointwise β α n g H hβ hBer t ht
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hK : Continuous (reducedKernel β n (logScale β 1 g)) := by unfold reducedKernel impulse; fun_prop
  have hec : Continuous e := by unfold e; fun_prop
  have h₂β : -(2*β-α)<0 := by linarith
  have h₃β : -(3*β-α)<0 := by linarith
  have hi₂ := integrableOn_exp_mul_Ioi h₂β 0
  have hi₃ := integrableOn_exp_mul_Ioi h₃β 0
  have hiM : IntegrableOn m (Ioi 0) := (hi₂.sub hi₃).const_mul _
  have hiE : IntegrableOn (fun t => ‖e t‖) (Ioi 0) := by
    refine hiM.mono' hec.norm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact he t ht.le
  refine ⟨hiE,(setIntegral_mono_on hiE hiM measurableSet_Ioi (fun t ht => he t ht.le)).trans_eq ?_⟩
  unfold m
  rw [integral_const_mul,integral_sub hi₂ hi₃,integral_exp_mul_Ioi h₂β,integral_exp_mul_Ioi h₃β]
  simp
  left
  have h2 : -1/(α-2*β)=(2*β-α)⁻¹ := by
    rw [show α-2*β= -(2*β-α) by ring,neg_div_neg_eq,one_div]
  have h3 : -1/(α-3*β)=(3*β-α)⁻¹ := by
    rw [show α-3*β= -(3*β-α) by ring,neg_div_neg_eq,one_div]
  rw [h2,h3]

#print axioms bernstein_weighted_L1_error
#print axioms log_scale_second_derivative
#print axioms impulse_step_hasDerivAt
#print axioms impulse_final_hasDerivAt

end MZResidue.Bernstein
