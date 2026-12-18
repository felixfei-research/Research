import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal
namespace HairerCritical

noncomputable def phase (u x : ℝ) : ℂ := Complex.exp (↑(u*x)*Complex.I)

@[simp] theorem norm_phase (u x : ℝ) : ‖phase u x‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

@[simp] theorem re_phase (u x : ℝ) : (phase u x).re=Real.cos (u*x) := by
  exact Complex.exp_ofReal_mul_I_re (u*x)

theorem phase_add (u x y : ℝ) : phase u (x+y)=phase u x*phase u y := by
  unfold phase
  rw [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem char_real_exp {T : ℝ≥0} (u : ℝ) :
    (∫ x, phase u x ∂gaussianReal 0 T) = (Real.exp (-(T:ℝ)*u^2/2):ℂ) := by
  rw [show (∫ x, phase u x ∂gaussianReal 0 T) = charFun (gaussianReal 0 T) u by
    rw [charFun_apply_real]
    simp [phase]]
  rw [charFun_gaussianReal,Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem gaussian_cos (x : ℝ) :
    ∫ u, Real.cos (u*x) ∂gaussianReal 0 1 = Real.exp (-x^2/2) := by
  have h : Integrable (fun u => phase x u) (gaussianReal 0 1) :=
    Integrable.of_bound (by unfold phase; fun_prop) 1 (by simp)
  have hh := integral_re h
  have hh' := congrArg Complex.re (char_real_exp (T:=1) x)
  change (∫ u, (phase x u).re ∂gaussianReal 0 1) = (∫ u, phase x u ∂gaussianReal 0 1).re at hh
  rw [hh'] at hh
  have he : ((↑(Real.exp (-(↑(1:ℝ≥0):ℝ)*x^2/2))):ℂ).re = Real.exp (-x^2/2) := by
    simp only [Complex.ofReal_re,NNReal.coe_one,neg_mul,one_mul]
  rw [he] at hh
  simpa only [re_phase,mul_comm] using hh

theorem cap_le_gaussian (x : ℝ) :
    min 1 (x^2) ≤ 3*(1-Real.exp (-x^2/2)) := by
  let v := x^2/2
  have hv : 0≤v := by dsimp [v]; positivity
  have he : Real.exp (-v) ≤ (1+v)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp v)
  have hf : min 1 (x^2) ≤ 3*(1-(1+v)⁻¹) := by
    rw [show 1-(1+v)⁻¹=v/(1+v) by field_simp; ring, ← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    by_cases h : x^2≤1
    · rw [min_eq_right h]
      have hh := mul_le_mul_of_nonneg_right h hv
      dsimp [v] at *
      nlinarith only [hh]
    · rw [min_eq_left (le_of_not_ge h)]
      dsimp [v]
      nlinarith only [le_of_not_ge h]
  calc
    _ ≤ 3*(1-(1+v)⁻¹) := hf
    _ ≤ 3*(1-Real.exp (-v)) := mul_le_mul_of_nonneg_left (sub_le_sub_left he _) (by norm_num)
    _ = _ := by rw [show -v = -x^2/2 by dsimp [v]; ring]

theorem integral_characteristic_to_clipped
    {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ→Measure Ω)
    [∀ j, IsProbabilityMeasure (μ j)]
    (D : ℕ→Ω→ℝ) (hD : ∀ j, Measurable (D j))
    (hchar : ∀ u : ℝ, Tendsto (fun j => ∫ z, phase u (D j z) ∂μ j) atTop (𝓝 1)) :
    Tendsto (fun j => ∫ z, min 1 ((D j z)^2) ∂μ j) atTop (𝓝 0) := by
  let G := gaussianReal 0 1
  let F (j : ℕ) (u : ℝ) (z : Ω) := 1-Real.cos (u*D j z)
  have hF (j) : Measurable (Function.uncurry (F j)) := by unfold F Function.uncurry; fun_prop
  have hfn (j) (u) (z) : 0≤F j u z := sub_nonneg.mpr (Real.cos_le_one _)
  have hf2 (j) (u) (z) : ‖F j u z‖≤2 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hfn j u z)]
    exact (show 1-Real.cos (u*D j z)≤2 by linarith [Real.neg_one_le_cos (u*D j z)])
  have hi (j) : Integrable (Function.uncurry (F j)) (G.prod (μ j)) :=
    Integrable.of_bound (hF j).aestronglyMeasurable 2 (ae_of_all _ (fun p => hf2 j p.1 p.2))
  have point (u) : Tendsto (fun j => ∫ z, F j u z ∂μ j) atTop (𝓝 0) := by
    have h := (Complex.continuous_re.tendsto 1).comp (hchar u)
    have hh (j) : (∫ z, F j u z ∂μ j) = 1-(∫ z, phase u (D j z) ∂μ j).re := by
      have hp : Integrable (fun z => phase u (D j z)) (μ j) :=
        Integrable.of_bound (by have := hD j; unfold phase; fun_prop) 1 (by simp)
      have hv : Integrable (fun z => Real.cos (u*D j z)) (μ j) := by
        simpa using Complex.reCLM.integrable_comp hp
      unfold F
      rw [integral_sub (integrable_const _) hv,integral_const]
      simp only [measureReal_univ_eq_one,smul_eq_mul,one_mul]
      have hh := integral_re hp
      change (∫ z, (phase u (D j z)).re ∂μ j) = (∫ z, phase u (D j z) ∂μ j).re at hh
      rw [← hh]
      simp only [re_phase]
    simp_rw [hh]
    simpa [Function.comp_def] using tendsto_const_nhds.sub h (f:= fun _ : ℕ => (1:ℝ))
  have hDCT := tendsto_integral_of_dominated_convergence
    (μ:=G) (F:=fun j u => ∫ z, F j u z ∂μ j) (f:=fun _ => (0:ℝ)) (fun _ => 2)
    (fun j => (hF j).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    (integrable_const _) (fun j => ae_of_all _ (fun u => by
      simpa using (norm_integral_le_of_norm_le_const (μ:=μ j) (ae_of_all _ (hf2 j u)))))
    (ae_of_all _ point)
  have hG j : (∫ u, ∫ z, F j u z ∂μ j ∂G) =
      ∫ z, 1-Real.exp (-(D j z)^2/2) ∂μ j := by
    rw [integral_integral_swap (hi j)]
    apply integral_congr_ae
    filter_upwards [] with z
    unfold F
    have hc : Integrable (fun u => Real.cos (u*D j z)) G := Integrable.of_bound
      (by fun_prop) 1 (ae_of_all _ (fun u => by
        rw [Real.norm_eq_abs,abs_le]; exact ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩))
    rw [integral_sub (integrable_const _) hc,integral_const,gaussian_cos]
    simp
  have hGlim : Tendsto (fun j => ∫ z, (1-Real.exp (-(D j z)^2/2)) ∂μ j) atTop (𝓝 0) := by
    simp only [hG,integral_zero] at hDCT
    exact hDCT
  apply squeeze_zero (g := fun j => 3*∫ z, (1-Real.exp (-(D j z)^2/2)) ∂μ j)
  · intro j
    exact integral_nonneg (fun z => le_min zero_le_one (sq_nonneg _))
  · intro j
    rw [←integral_const_mul]
    apply integral_mono_of_nonneg (ae_of_all _ (fun _ => le_min zero_le_one (sq_nonneg _)))
      (Integrable.of_bound (by have := hD j; fun_prop) 3 (ae_of_all _ (fun z => by
        have h : Real.exp (-(D j z)^2/2)≤1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (D j z)])
        rw [Real.norm_eq_abs,abs_of_nonneg (by linarith)]
        linarith [Real.exp_pos (-(D j z)^2/2)])))
      (ae_of_all _ (fun z=>cap_le_gaussian (D j z)))
  · simpa using hGlim.const_mul (3:ℝ)

end HairerCritical
