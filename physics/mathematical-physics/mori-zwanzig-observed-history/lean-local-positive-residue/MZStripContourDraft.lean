import MZStripAsymptoticDraft
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Prod

open Set Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.Elementwise ComplexOrder
namespace MZResidue
set_option maxHeartbeats 650000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private def onLine (x y : ℝ) : ℂ := (x:ℂ) + (y:ℂ)*Complex.I

@[simp] private theorem onLine_re (x y : ℝ) : (onLine x y).re=x := by simp [onLine]
@[simp] private theorem onLine_im (x y : ℝ) : (onLine x y).im=y := by simp [onLine]
private theorem continuous_onLine (x : ℝ) : Continuous (onLine x) := by
  unfold onLine
  fun_prop

private theorem norm_line_ge_im (x y : ℝ) : ‖y‖≤‖onLine x y‖ := by
  simpa only [Real.norm_eq_abs,onLine_im] using Complex.abs_im_le_norm (onLine x y)
private theorem norm_line_ge_re (x y : ℝ) : x≤‖onLine x y‖ := by
  simpa only [onLine_re] using Complex.re_le_norm (onLine x y)

private theorem integrable_line_weight :
    Integrable (fun y : ℝ => 1/(1+‖y‖)^4) := by
  have hn : (Module.finrank ℝ ℝ : ℝ) < (4:ℝ) := by simp
  have h := integrable_one_add_norm (E := ℝ) (μ := (volume : Measure ℝ)) hn
  convert h using 1
  ext y
  rw [Real.rpow_neg (by positivity), show (4:ℝ)=((4:ℕ):ℝ) by norm_num,
    Real.rpow_natCast, one_div]

private theorem tail_weight {A R a : ℝ} {V : ℂ → F}
    (hA : 0≤A) (h : ∀ z, a≤z.re → R≤‖z‖ → ‖V z‖≤A/‖z‖^4)
    {x y : ℝ} (hx : a≤x) (hR : R≤‖onLine x y‖) (h1 : 1≤‖onLine x y‖) :
    ‖V (onLine x y)‖≤(16*A)/(1+‖y‖)^4 := by
  have hp : 0<‖onLine x y‖ := by linarith
  have hh : 1+‖y‖≤2*‖onLine x y‖ := by
    have := norm_line_ge_im x y
    linarith
  calc
    _ ≤ A/‖onLine x y‖^4 := h _ (by simpa) hR
    _ = (16*A)/(2*‖onLine x y‖)^4 := by field_simp <;> ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)

private theorem line_majorant {a A R : ℝ} {V : ℂ → F} (hA : 0≤A)
    (h : ∀ z, a≤z.re → R≤‖z‖ → ‖V z‖≤A/‖z‖^4)
    {x : ℝ} (hx : a≤x) (hc : Continuous (fun y => V (onLine x y))) :
    ∃ C≥0, ∀ y, ‖V (onLine x y)‖≤C/(1+‖y‖)^4 := by
  let R₀ := max 1 R
  have h_comp : IsCompact (Metric.closedBall (0:ℝ) R₀) := isCompact_closedBall _ _
  obtain ⟨D,hD⟩ := h_comp.bddAbove_image (f := fun y => ‖V (onLine x y)‖*(1+‖y‖)^4)
    ((hc.norm.mul (by fun_prop)).continuousOn)
  let C := max (16*A) D
  have hC : 0≤C := (show 0≤16*A by positivity).trans (le_max_left _ _)
  refine ⟨C,hC,fun y => ?_⟩
  by_cases hy : y∈Metric.closedBall (0:ℝ) R₀
  · exact (le_div_iff₀ (by positivity)).mpr
      ((hD (Set.mem_image_of_mem _ hy)).trans (le_max_right _ _))
  · have hty : R₀≤‖y‖ := by
      have hy' : ¬‖y‖≤R₀ := by simpa [Metric.mem_closedBall,dist_zero_right] using hy
      exact (lt_of_not_ge hy').le
    have hRy := hty.trans (norm_line_ge_im x y)
    exact (tail_weight hA h hx ((le_max_right _ _).trans hRy) ((le_max_left _ _).trans hRy)).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

noncomputable def contourInput (V : ℂ → F) (t : ℝ) (z : ℂ) : F :=
  Complex.exp (z*(t:ℂ)) • V z

private theorem contourInput_norm (V : ℂ → F) (t : ℝ) (z : ℂ) :
    ‖contourInput V t z‖=Real.exp (z.re*t)*‖V z‖ := by
  rw [contourInput,norm_smul,Complex.norm_exp]
  simp [Complex.mul_re]

private theorem contour_line_integrable {a A R : ℝ} {V : ℂ → F} (hA : 0≤A)
    (h : ∀ z, a≤z.re → R≤‖z‖ → ‖V z‖≤A/‖z‖^4)
    {x : ℝ} (hx : a≤x) (hc : Continuous (fun y => V (onLine x y))) (t : ℝ) :
    Integrable (fun y => contourInput V t (onLine x y)) := by
  obtain ⟨C,hC,hM⟩ := line_majorant hA h hx hc
  refine ((integrable_line_weight).const_mul (Real.exp (x*t)*C)).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold contourInput
    exact ((Complex.continuous_exp.comp ((continuous_onLine x).mul continuous_const)).smul hc)
  · filter_upwards with y
    simp only [contourInput_norm, onLine_re]
    simpa only [mul_one_div,mul_div_assoc] using
      (mul_le_mul_of_nonneg_left (hM y) (Real.exp_nonneg (x*t)))

noncomputable def contourVertical (V : ℂ → F) (x t : ℝ) : F :=
  ∫ y : ℝ, contourInput V t (onLine x y)

private theorem horizontal_vanish {a A R x₀ x₁ : ℝ} {V : ℂ → F}
    (hA : 0≤A) (h : ∀ z, a≤z.re → R≤‖z‖ → ‖V z‖≤A/‖z‖^4)
    (hxa : a≤x₀) (horder : x₀≤x₁) (t : ℝ) (sgn : ℝ) (hsgn : |sgn|=1) :
    Tendsto (fun Y : ℝ => ∫ x in x₀..x₁, contourInput V t (onLine x (sgn*Y))) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  let B := Real.exp (max (x₀*t) (x₁*t))*A* |x₁-x₀|
  have hBt : Tendsto (fun Y : ℝ => B/Y^4) atTop (𝓝 0) := by
    have hp : Tendsto (fun Y : ℝ => Y^4) atTop atTop := tendsto_pow_atTop (by decide : 4≠0)
    simpa only [div_eq_mul_inv,mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hp)
  refine squeeze_zero' (Eventually.of_forall (fun x => norm_nonneg _)) ?_ hBt
  filter_upwards [eventually_ge_atTop R, eventually_gt_atTop (0:ℝ)] with Y hRY hY
  have he (x : ℝ) (hx : x∈Set.uIoc x₀ x₁) :
      ‖contourInput V t (onLine x (sgn*Y))‖≤Real.exp (max (x₀*t) (x₁*t))*A/Y^4 := by
    rw [Set.uIoc_of_le horder] at hx
    have hnorm : Y≤‖onLine x (sgn*Y)‖ := by
      simpa [Real.norm_eq_abs,abs_mul,hsgn,abs_of_pos hY] using (norm_line_ge_im x (sgn*Y))
    have htmax : x*t≤max (x₀*t) (x₁*t) := by
      rcases le_total 0 t with ht|ht
      · exact (mul_le_mul_of_nonneg_right hx.2 ht).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_right hx.1.le ht).trans (le_max_left _ _)
    rw [contourInput_norm,onLine_re,mul_div_assoc]
    exact mul_le_mul (Real.exp_le_exp.mpr htmax)
      ((h _ (by simpa using hxa.trans hx.1.le) (hRY.trans hnorm)).trans
        (div_le_div_of_nonneg_left hA (by positivity) (by gcongr)))
      (norm_nonneg _) (Real.exp_nonneg _)
  exact (intervalIntegral.norm_integral_le_of_norm_le_const he).trans_eq (by dsimp [B]; ring)

theorem contour_vertical_shift {a A R : ℝ} {V : ℂ → F} (hA : 0≤A)
    (h : ∀ z, a≤z.re → R≤‖z‖ → ‖V z‖≤A/‖z‖^4)
    (hV : ∀ z, a≤z.re → AnalyticAt ℂ V z)
    {x₀ x₁ : ℝ} (hxa : a≤x₀) (horder : x₀≤x₁) (t : ℝ) :
    contourVertical V x₀ t = contourVertical V x₁ t := by
  have hxb := hxa.trans horder
  have cLine (x : ℝ) (hx : a≤x) : Continuous (fun y => V (onLine x y)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (hV _ (by simpa)).continuousAt.comp (continuous_onLine x).continuousAt
  have lower := contour_line_integrable hA h hxa (cLine x₀ hxa) t
  have upper := contour_line_integrable hA h hxb (cLine x₁ hxb) t
  have horNeg := horizontal_vanish hA h hxa horder t (-1) (by norm_num)
  have horPos := horizontal_vanish hA h hxa horder t 1 (by norm_num)
  simp only [neg_mul,one_mul] at horNeg horPos
  have tr₀ := intervalIntegral_tendsto_integral lower tendsto_neg_atTop_atBot tendsto_id
  have tr₁ := intervalIntegral_tendsto_integral upper tendsto_neg_atTop_atBot tendsto_id
  have tr := ((horNeg.sub horPos).add (tr₁.const_smul Complex.I)).sub (tr₀.const_smul Complex.I)
  have ev : ∀ᶠ Y : ℝ in atTop,
      (∫ x in x₀..x₁, contourInput V t (onLine x (-Y))) -
      (∫ x in x₀..x₁, contourInput V t (onLine x Y)) +
      Complex.I • (∫ y in -Y..Y, contourInput V t (onLine x₁ y)) -
      Complex.I • (∫ y in -Y..Y, contourInput V t (onLine x₀ y)) = 0 := by
    apply Eventually.of_forall
    intro Y
    have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (contourInput V t) (onLine x₀ (-Y)) (onLine x₁ Y) ?_
    · simpa [onLine] using H
    · intro z hz
      have hza : a≤z.re := by
        have hzre := hz.1
        change z.re∈Set.uIcc (onLine x₀ (-Y)).re (onLine x₁ Y).re at hzre
        simp only [onLine_re, uIcc_of_le horder] at hzre
        exact hxa.trans hzre.1
      apply AnalyticAt.differentiableWithinAt
      unfold contourInput
      exact ((analyticAt_id.mul analyticAt_const).cexp.smul (hV z hza))
  have h0 := tendsto_nhds_unique (tr.congr' ev) (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:F)) atTop (𝓝 0))
  change 0 - 0 + Complex.I • contourVertical V x₁ t - Complex.I • contourVertical V x₀ t = 0 at h0
  have hs : Complex.I • contourVertical V x₁ t = Complex.I • contourVertical V x₀ t := by
    simpa only [sub_self,zero_add,sub_eq_zero] using h0
  exact ((smul_right_injective F Complex.I_ne_zero) hs).symm


private theorem contourVertical_norm_le {V : ℂ → F} {x t C : ℝ}
    (hc : Continuous (fun y => V (onLine x y)))
    (h : ∀ y, ‖V (onLine x y)‖≤C/(1+‖y‖)^4) :
    ‖contourVertical V x t‖ ≤ (Real.exp (x*t)*C) * (∫ y : ℝ, 1/(1+‖y‖)^4) := by
  calc
    _ ≤ ∫ y : ℝ, ‖contourInput V t (onLine x y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ, (Real.exp (x*t)*C) * (1/(1+‖y‖)^4) := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ fun _ => norm_nonneg _
      · exact integrable_line_weight.const_mul _
      · exact ae_of_all _ fun y => by
          simp only [contourInput_norm,onLine_re]
          simpa only [mul_one_div,mul_div_assoc] using
            (mul_le_mul_of_nonneg_left (h y) (Real.exp_nonneg (x*t)))
    _ = _ := integral_const_mul _ _

theorem contour_vertical_causal {a A R : ℝ} {V : ℂ → F} (hA : 0≤A)
    (h : ∀ z, a≤z.re → R≤‖z‖ → ‖V z‖≤A/‖z‖^4)
    (hV : ∀ z, a≤z.re → AnalyticAt ℂ V z)
    {x t : ℝ} (hx : a≤x) (ht : t<0) : contourVertical V x t=0 := by
  have hA₀ : Tendsto (fun x' : ℝ =>
      (Real.exp (x'*t)*(16*A))*(∫ y : ℝ, 1/(1+‖y‖)^4)) atTop (𝓝 0) := by
    have hE := Real.tendsto_exp_atBot.comp
      ((tendsto_mul_const_atBot_of_neg ht).mpr tendsto_id)
    simpa only [zero_mul] using (hE.mul tendsto_const_nhds).mul tendsto_const_nhds
  have ht₀ : Tendsto (fun x' : ℝ => ‖contourVertical V x' t‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hA₀
    filter_upwards [eventually_ge_atTop x,eventually_ge_atTop (max 1 R)] with x' hxx' hf
    apply contourVertical_norm_le
    · apply continuous_iff_continuousAt.mpr
      intro y
      exact (hV _ (by simpa using hx.trans hxx')).continuousAt.comp
        (continuous_onLine x').continuousAt
    · intro y
      have hbf := hf.trans (norm_line_ge_re x' y)
      exact tail_weight hA h (hx.trans hxx') ((le_max_right _ _).trans hbf)
        ((le_max_left _ _).trans hbf)
  have hev : ∀ᶠ x' in (atTop : Filter ℝ), ‖contourVertical V x' t‖=‖contourVertical V x t‖ := by
    filter_upwards [eventually_ge_atTop x] with x' hx'
    rw [contour_vertical_shift hA h hV hx hx' t]
  exact norm_eq_zero.mp (tendsto_nhds_unique
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => ‖contourVertical V x t‖) atTop
      (𝓝 ‖contourVertical V x t‖))
    (ht₀.congr' hev))

private theorem contour_poly_decay (a : ℝ) (ha : 0<a) (n : ℕ) (t : ℝ) (ht : 0<t) :
    ‖(t:ℂ)^n / (n.factorial:ℂ)‖ ≤ a⁻¹^n * Real.exp (a*t) := by
  have h:= Real.pow_div_factorial_le_exp (a*t) (mul_nonneg ha.le ht.le) n
  have hn : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,
    ←Complex.ofReal_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn]
  calc
    _ = a⁻¹^n * ((a*t)^n/(n.factorial:ℝ)) := by
      rw [mul_pow]
      rw [←mul_div_assoc, ←mul_assoc, ←mul_pow, inv_mul_cancel₀ ha.ne', one_pow, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

private theorem contour_poly_laplace (z : ℂ) (hz : 0<z.re) (n : ℕ) :
    laplace (fun t => (t:ℂ)^n/(n.factorial:ℂ)) z = z⁻¹^(n+1) := by
  let a := z.re/2
  have ha : 0<a := by dsimp [a]; linarith
  have hz0 : z≠0 := fun he => by simp [he] at hz
  have hd : 0< -a+z.re := by dsimp [a]; linarith
  induction n with
  | zero =>
    have hh := laplace_ibp (fun t => (t:ℂ)^0/(0:ℕ).factorial) (fun _ => 0)
      1 0 (-a) (by norm_num) (by fun_prop) continuousOn_const
      (fun t _ => by simpa using (hasDerivAt_const t (1:ℂ)))
      (fun t ht => by simpa only [pow_zero,inv_pow,neg_neg] using contour_poly_decay a ha 0 t ht)
      (fun t _ => by simp) z hd
    have hL : z * laplace (fun _ => (1:ℂ)) z = 1 := by
      simpa [laplace] using hh
    have hL' : laplace (fun _ => (1:ℂ)) z = z⁻¹ := by
      apply mul_left_cancel₀ hz0
      rw [hL,mul_inv_cancel₀ hz0]
    simpa using hL' 
  | succ m ih =>
    have hcast : ((m.factorial:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have hm : (m+1:ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero m
    have hD (t : ℝ) : HasDerivAt (fun t : ℝ => (t:ℂ)^(m+1)/((m+1).factorial:ℂ))
        ((t:ℂ)^m/(m.factorial:ℂ)) t := by
      have hs := (((hasDerivAt_id (t:ℂ)).pow (m+1)).div_const
        ((m+1).factorial:ℂ)).comp_ofReal
      convert hs using 1
      simp only [Nat.add_one_sub_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_one, id_eq]
      field_simp
    have hh := laplace_ibp
      (fun t => (t:ℂ)^(m+1)/((m+1).factorial:ℂ))
      (fun t => (t:ℂ)^m/(m.factorial:ℂ))
      (a⁻¹^(m+1)) (a⁻¹^m) (-a) (by positivity)
      (by fun_prop) (by fun_prop) (fun t _ => hD t)
      (fun t ht => by simpa only [neg_neg] using contour_poly_decay a ha (m+1) t ht)
      (fun t ht => by simpa only [neg_neg] using contour_poly_decay a ha m t ht)
      z hd
    simp only [Complex.ofReal_zero,zero_pow (Nat.succ_ne_zero m),zero_div,zero_add,ih] at hh
    apply mul_left_cancel₀ hz0
    rw [hh, pow_succ' z⁻¹ (m+1), ←mul_assoc, mul_inv_cancel₀ hz0, one_mul]

theorem contour_shifted_power_laplace (z : ℂ) (b : ℝ) (hz : 0<z.re+b) (n : ℕ) :
    laplace (fun t => Complex.exp (-(b:ℂ)*(t:ℂ))*((t:ℂ)^n/(n.factorial:ℂ))) z =
      (z+(b:ℂ))⁻¹^(n+1) := by
  rw [←contour_poly_laplace (z+(b:ℂ)) (by simpa) n]
  unfold laplace
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [←mul_assoc,←Complex.exp_add]
  congr 2
  ring

/-- The signed vertical-side integral of the Cauchy kernel centered at the pole height. -/
theorem vertical_reciprocal_symmetric (a : ℝ) (ha : a≠0) (Y : ℝ) :
    (∫ y : ℝ in -Y..Y, (onLine a y)⁻¹) = (2*Real.arctan (Y/a):ℝ) := by
  have hz (y : ℝ) : onLine a y≠0 := by
    intro he
    exact ha (by simpa using congrArg Complex.re he)
  have hc : Continuous (fun y => (onLine a y)⁻¹) :=
    (continuous_onLine a).inv₀ hz
  have hi : IntervalIntegrable (fun y => (onLine a y)⁻¹) volume (-Y) Y :=
    hc.intervalIntegrable _ _
  apply Complex.ext
  · change Complex.reCLM (∫ y in -Y..Y, (onLine a y)⁻¹) = _
    rw [←Complex.reCLM.intervalIntegral_comp_comm hi]
    simp only [Complex.reCLM_apply,Complex.ofReal_re,Complex.inv_re,
      Complex.normSq_apply,onLine_re,onLine_im]
    have hD (y : ℝ) : HasDerivAt (fun s => Real.arctan (s/a))
        (a/(a*a+y*y)) y := by
      convert (Real.hasDerivAt_arctan (y/a)).comp y ((hasDerivAt_id y).div_const a) using 1
      have hp : a*a+y*y≠0 := by nlinarith [sq_pos_of_ne_zero ha,sq_nonneg y]
      field_simp
    have hf : Continuous (fun y : ℝ => a/(a*a+y*y)) :=
      continuous_const.div (continuous_const.add (continuous_id.mul continuous_id))
        (fun y => by nlinarith [sq_pos_of_ne_zero ha,sq_nonneg y])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hD y) (hf.intervalIntegrable _ _)]
    rw [neg_div,Real.arctan_neg]
    ring
  · change Complex.imCLM (∫ y in -Y..Y, (onLine a y)⁻¹) = _
    rw [←Complex.imCLM.intervalIntegral_comp_comm hi]
    simp only [Complex.imCLM_apply,Complex.ofReal_im,Complex.inv_im,
      Complex.normSq_apply,onLine_re,onLine_im]
    let f := fun y : ℝ => -y/(a*a+y*y)
    change (∫ y : ℝ in -Y..Y, f y)=0
    have hs := intervalIntegral.integral_comp_neg (f := f) (a := -Y) (b := Y)
    simp only [neg_neg] at hs
    have hf : (fun y => f (-y)) = fun y => -(f y) := by
      funext y
      simp [f,neg_div]
    rw [hf,intervalIntegral.integral_neg] at hs
    linarith

/-- Actual positive-time Laplace pairing of the vertical reconstruction.
Only the Cauchy formula for the last vertical resolvent integral remains to be applied. -/
theorem contour_laplace_fubini {a A R : ℝ} {V : ℂ → F} (hA : 0≤A)
    (h : ∀ z, a≤z.re → R≤‖z‖ → ‖V z‖≤A/‖z‖^4)
    {x : ℝ} (hx : a≤x) (hc : Continuous (fun y => V (onLine x y)))
    (z : ℂ) (hz : x<z.re) :
    (∫ t : ℝ in Ioi 0, Complex.exp (-z*(t:ℂ)) • contourVertical V x t) =
     ∫ y : ℝ, (z-onLine x y)⁻¹ • V (onLine x y) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let g := fun t y : ℝ => Complex.exp ((onLine x y-z)*(t:ℂ)) • V (onLine x y)
  have hm (q : ℝ × ℝ) :
      ‖g q.1 q.2‖=Real.exp ((x-z.re)*q.1)*‖V (onLine x q.2)‖ := by
    simp [g,norm_smul,Complex.norm_exp,Complex.mul_re,Complex.sub_re]
  have hm₁ : Integrable (fun t : ℝ => Real.exp ((x-z.re)*t)) μ :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hVA : Integrable (fun y => V (onLine x y)) := by
    simpa [contourInput] using contour_line_integrable hA h hx hc 0
  have hCG : Continuous (Function.uncurry g) := by
    unfold Function.uncurry g
    exact (Complex.continuous_exp.comp (((continuous_onLine x).comp continuous_snd).sub
      continuous_const |>.mul (Complex.continuous_ofReal.comp continuous_fst))).smul
      (hc.comp continuous_snd)
  have hMajor : Integrable (fun q : ℝ × ℝ =>
      Real.exp ((x-z.re)*q.1)*‖V (onLine x q.2)‖) (μ.prod volume) :=
    hm₁.mul_prod hVA.norm
  have hG : Integrable (Function.uncurry g) (μ.prod volume) :=
    hMajor.mono' hCG.aestronglyMeasurable (ae_of_all _ fun q => le_of_eq (hm q))
  change (∫ t : ℝ, Complex.exp (-z*(t:ℂ)) • contourVertical V x t ∂μ) = _
  calc
    _ = ∫ t : ℝ, (∫ y : ℝ, g t y) ∂μ := by
      apply integral_congr_ae
      apply ae_of_all
      intro t
      change Complex.exp (-z*(t:ℂ)) • (∫ y : ℝ, contourInput V t (onLine x y)) =
        ∫ y : ℝ, g t y
      rw [←integral_smul]
      apply integral_congr_ae
      apply ae_of_all
      intro y
      simp only [g,contourInput,smul_smul,←Complex.exp_add]
      congr 2
      ring
    _ = ∫ y : ℝ, (∫ t : ℝ, g t y ∂μ) := integral_integral_swap hG
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro y
      have hzy : (onLine x y-z).re<0 := by simp [Complex.sub_re,sub_neg.mpr hz]
      change (∫ t : ℝ in Ioi 0, Complex.exp ((onLine x y-z)*(t:ℂ)) • V (onLine x y)) = _
      rw [integral_smul_const,integral_exp_mul_complex_Ioi hzy]
      simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div,one_div]
      rw [←inv_neg, neg_sub]

private theorem analytic_divided_difference (V : ℂ → F) (z : ℂ) (hV : AnalyticAt ℂ V z) :
    ∃ Q : ℂ → F, AnalyticAt ℂ Q z ∧
      ∀ᶠ w : ℂ in 𝓝[≠] z,Q w=(w-z)⁻¹ • (V w-V z) := by
  have hH : AnalyticAt ℂ (fun w => V w-V z) z := hV.sub analyticAt_const
  have ho : (1:ℕ∞) ≤ analyticOrderAt (fun w => V w-V z) z :=
    ENat.one_le_iff_ne_zero.mpr (analyticOrderAt_ne_zero.mpr ⟨hH,sub_self _⟩)
  obtain ⟨Q,hQa,hQ⟩ := (natCast_le_analyticOrderAt hH (n := 1)).mp (by simpa using ho)
  refine ⟨Q,hQa,?_⟩
  filter_upwards [hQ.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw hn
  change V w-V z=(w-z)^1 • Q w at hw
  change w≠z at hn
  rw [hw,pow_one,smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hn),one_smul]

private theorem cauchy_divided_patch {V : ℂ → F} {a : ℝ} {z : ℂ} (hz : a≤z.re)
    (hV : ∀ w, a≤w.re → AnalyticAt ℂ V w) :
    ∃ Q : ℂ → F,(∀ w,a≤w.re → AnalyticAt ℂ Q w) ∧
      (∀ w,w≠z → Q w=(w-z)⁻¹ • (V w-V z)) := by
  classical
  obtain ⟨D,hD,hDe⟩ := analytic_divided_difference V z (hV z hz)
  let Q := fun w : ℂ => if w=z then D z else (w-z)⁻¹ • (V w-V z)
  have Qe (w : ℂ) (hw : w≠z) : Q w=(w-z)⁻¹ • (V w-V z) := if_neg hw
  refine ⟨Q,?_,Qe⟩
  intro w hw
  by_cases hp : w=z
  · subst w
    apply hD.congr
    have ht := eventually_nhdsWithin_iff.mp hDe
    filter_upwards [ht] with s hs
    by_cases hsz : s=z
    · subst s
      simp [Q]
    · exact (hs hsz).trans (Qe s hsz).symm
  · apply (((analyticAt_id.sub analyticAt_const).fun_inv (sub_ne_zero.mpr hp)).smul
      ((hV w hw).sub analyticAt_const)).congr
    exact (eventually_ne_nhds hp).mono (fun s hs => (Qe s hs).symm)

private theorem cauchy_side_split {V Q : ℂ → F} {z : ℂ} {x Y : ℝ}
    (hx : x≠z.re) (hc : Continuous (fun y => V (onLine x y)))
    (hq : ∀ w,w≠z → Q w=(w-z)⁻¹ • (V w-V z)) :
    (∫ y : ℝ in z.im-Y..z.im+Y, Q (onLine x y)) =
    (∫ y : ℝ in z.im-Y..z.im+Y, (onLine x y-z)⁻¹ • V (onLine x y)) -
      (2 * Real.arctan (Y/(x-z.re)):ℝ) • V z := by
  have hne (y : ℝ) : onLine x y≠z := fun he => hx (by simpa using congrArg Complex.re he)
  have hi : Continuous (fun y => (onLine x y-z)⁻¹) :=
    ((continuous_onLine x).sub continuous_const).inv₀ (fun y => sub_ne_zero.mpr (hne y))
  have e1 (y : ℝ) : Q (onLine x y) =
      (onLine x y-z)⁻¹ • V (onLine x y) - (onLine x y-z)⁻¹ • V z := by
    rw [hq _ (hne y),smul_sub]
  simp_rw [e1]
  rw [intervalIntegral.integral_sub ((hi.smul hc).intervalIntegrable _ _)
    ((hi.smul continuous_const).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_smul_const]
  have hShift :
      (∫ y : ℝ in z.im-Y..z.im+Y,(onLine x y-z)⁻¹) =
      ∫ y : ℝ in -Y..Y, (onLine (x-z.re) y)⁻¹ := by
    rw [show z.im-Y=(-Y)+z.im by ring, show z.im+Y=Y+z.im by ring,
      ←intervalIntegral.integral_comp_add_right (fun y => (onLine x y-z)⁻¹) z.im]
    apply intervalIntegral.integral_congr
    intro y _
    apply congrArg Inv.inv
    apply Complex.ext <;> simp [Complex.sub_re,Complex.sub_im]
  rw [hShift,vertical_reciprocal_symmetric _ (sub_ne_zero.mpr hx)]
  rfl

private theorem cauchy_side_integrable {a A R x : ℝ} {V : ℂ → F} {z : ℂ} (hA : 0≤A)
    (h : ∀ w,a≤w.re → R≤‖w‖ → ‖V w‖≤A/‖w‖^4)
    (hx : a≤x) (hxe : x≠z.re) (hc : Continuous (fun y => V (onLine x y))) :
    Integrable (fun y => (onLine x y-z)⁻¹ • V (onLine x y)) := by
  obtain ⟨C,hC,hM⟩ := line_majorant hA h hx hc
  have hnx : 0 < |x-z.re| := abs_pos.mpr (sub_ne_zero.mpr hxe)
  have hD (y : ℝ) : |x-z.re|≤‖onLine x y-z‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (onLine x y-z)
  have hnc (y : ℝ) : onLine x y-z≠0 := norm_pos_iff.mp (hnx.trans_le (hD y))
  refine (integrable_line_weight.const_mul (|x-z.re|⁻¹*C)).mono' ?_ ?_
  · exact (((continuous_onLine x).sub continuous_const).inv₀ hnc |>.smul hc).aestronglyMeasurable
  · exact ae_of_all _ fun y => by
      rw [norm_smul,norm_inv]
      simpa only [mul_one_div,mul_div_assoc] using
        (mul_le_mul (inv_anti₀ hnx (hD y)) (hM y) (norm_nonneg _)
          (inv_nonneg.mpr hnx.le))

private theorem cauchy_horizontals_vanish {a A R l r : ℝ} {V Q : ℂ → F} {z : ℂ}
    (hA : 0≤A)
    (h : ∀ w,a≤w.re → R≤‖w‖ → ‖V w‖≤A/‖w‖^4) (hl : a≤l) (hlr : l≤r)
    (hQ : ∀ w,w≠z → Q w=(w-z)⁻¹ • (V w-V z)) (s : ℝ) (hs : |s|=1) :
    Tendsto (fun Y : ℝ => ∫ x in l..r, Q (onLine x (z.im+s*Y))) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  let B := (A+‖V z‖)* |r-l|
  have hBt : Tendsto (fun Y : ℝ => B/Y) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => B) atTop (𝓝 B)).mul tendsto_inv_atTop_zero
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hBt
  filter_upwards [eventually_ge_atTop (|z.im|+max 1 R), eventually_gt_atTop (0:ℝ)] with
    Y hY hY₀
  have hb (x : ℝ) (hx : x∈Set.uIoc l r) : ‖Q (onLine x (z.im+s*Y))‖≤(A+‖V z‖)/Y := by
    rw [Set.uIoc_of_le hlr] at hx
    let w := onLine x (z.im+s*Y)
    have hwIm : w.im=z.im+s*Y := by simp [w]
    have hsY : |s*Y|=Y := by simp [abs_mul,hs,abs_of_pos hY₀]
    have hR₀ : max 1 R≤‖w‖ := by
      have H := Complex.abs_im_le_norm w
      have T := abs_add_le (z.im+s*Y) (-z.im)
      rw [hwIm] at H
      rw [show z.im+s*Y + -z.im = s*Y by ring,hsY,abs_neg] at T
      linarith
    have hDen : Y≤‖w-z‖ := by
      have H := Complex.abs_im_le_norm (w-z)
      rw [Complex.sub_im,hwIm,show z.im+s*Y-z.im=s*Y by ring,hsY] at H
      exact H
    have hne : w≠z := sub_ne_zero.mp (norm_pos_iff.mp (hY₀.trans_le hDen))
    have hVw : ‖V w‖≤A :=
      (h w (by simpa [w] using hl.trans hx.1.le) ((le_max_right _ _).trans hR₀)).trans
        (div_le_self hA (((le_max_left _ _).trans hR₀).trans
          (le_self_pow₀ ((le_max_left _ _).trans hR₀) (by decide))))
    change ‖Q w‖≤_
    rw [hQ w hne,norm_smul,norm_inv,div_eq_mul_inv,mul_comm (A+‖V z‖)]
    exact mul_le_mul (inv_anti₀ hY₀ hDen) ((norm_sub_le _ _).trans (by gcongr))
      (norm_nonneg _) (inv_nonneg.mpr hY₀.le)
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_eq (by dsimp [B]; ring)

private theorem vertical_arctan_limit_pos {u : ℝ} (hu : 0<u) :
    Tendsto (fun Y : ℝ => 2*Real.arctan (Y/u)) atTop (𝓝 Real.pi) := by
  have h := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    ((tendsto_mul_const_atTop_of_pos (inv_pos.mpr hu)).2 tendsto_id)
  have ht := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (2:ℝ)) atTop (𝓝 2)).mul h
  have hcalc : (2:ℝ)*(Real.pi/2)=Real.pi := by ring
  rw [hcalc] at ht
  simpa only [div_eq_mul_inv,Function.comp_def] using ht

private theorem vertical_arctan_limit_neg {u : ℝ} (hu : u<0) :
    Tendsto (fun Y : ℝ => 2*Real.arctan (Y/u)) atTop (𝓝 (-Real.pi)) := by
  have h := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    ((tendsto_mul_const_atBot_of_neg (show u⁻¹<0 from inv_lt_zero.mpr hu)).2 tendsto_id)
  have ht := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (2:ℝ)) atTop (𝓝 2)).mul h
  have hcalc : (2:ℝ)*(-(Real.pi/2))=-Real.pi := by ring
  rw [hcalc] at ht
  simpa only [div_eq_mul_inv,Function.comp_def] using ht

theorem actual_cauchy_line {a A R x : ℝ} {V : ℂ → F} (hA : 0≤A)
    (h : ∀ w,a≤w.re → R≤‖w‖ → ‖V w‖≤A/‖w‖^4)
    (hV : ∀ w,a≤w.re → AnalyticAt ℂ V w)
    (hx : a≤x) (z : ℂ) (hz : x<z.re) :
    (2*Real.pi:ℝ) • V z = ∫ y : ℝ, (z-onLine x y)⁻¹ • V (onLine x y) := by
  let S := fun r : ℝ => ∫ y : ℝ, (onLine r y-z)⁻¹ • V (onLine r y)
  obtain ⟨Q,hQa,hQ⟩ := cauchy_divided_patch (hx.trans hz.le) hV
  have cLine (r : ℝ) (hr : a≤r) : Continuous (fun y => V (onLine r y)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (hV _ (by simpa)).continuousAt.comp (continuous_onLine r).continuousAt
  have hLo : Tendsto (fun Y : ℝ => z.im-Y) atTop atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [eventually_ge_atTop (z.im-b)] with Y hY
    linarith
  have hHi : Tendsto (fun Y : ℝ => z.im+Y) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b-z.im)] with Y hY
    linarith
  have hXY (r : ℝ) (hr : z.re<r) : S r-S x=(2*Real.pi:ℝ) • V z := by
    have hr₀ : a≤r := hx.trans (hz.trans hr).le
    have hside (s : ℝ) (hs : a≤s) (hne : s≠z.re) :=
      intervalIntegral_tendsto_integral (cauchy_side_integrable hA h hs hne (cLine s hs)) hLo hHi
    have hright := (hside r hr₀ hr.ne').sub
      ((vertical_arctan_limit_pos (sub_pos.mpr hr)).smul
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => V z) atTop (𝓝 (V z))))
    have hleft := (hside x hx hz.ne).sub
      ((vertical_arctan_limit_neg (sub_neg.mpr hz)).smul
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => V z) atTop (𝓝 (V z))))
    have hrightQ : Tendsto (fun Y : ℝ => ∫ y in z.im-Y..z.im+Y,Q (onLine r y)) atTop
        (𝓝 (S r-Real.pi • V z)) :=
      hright.congr' (Eventually.of_forall fun Y =>
        (cauchy_side_split hr.ne' (cLine r hr₀) hQ).symm)
    have hleftQ : Tendsto (fun Y : ℝ => ∫ y in z.im-Y..z.im+Y,Q (onLine x y)) atTop
        (𝓝 (S x-(-Real.pi) • V z)) :=
      hleft.congr' (Eventually.of_forall fun Y =>
        (cauchy_side_split hz.ne (cLine x hx) hQ).symm)
    have hn := cauchy_horizontals_vanish hA h hx (hz.trans hr).le hQ (-1) (by norm_num)
    have hp := cauchy_horizontals_vanish hA h hx (hz.trans hr).le hQ 1 (by norm_num)
    simp only [neg_mul,one_mul,sub_eq_add_neg] at hn hp
    have ht := ((hn.sub hp).add (hrightQ.const_smul Complex.I)).sub (hleftQ.const_smul Complex.I)
    have he : ∀ᶠ Y : ℝ in atTop,
        (∫ s in x..r,Q (onLine s (z.im + -Y))) -
        (∫ s in x..r,Q (onLine s (z.im+Y))) +
        Complex.I • (∫ y in z.im-Y..z.im+Y,Q (onLine r y)) -
        Complex.I • (∫ y in z.im-Y..z.im+Y,Q (onLine x y)) = 0 := by
      apply Eventually.of_forall
      intro Y
      have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Q
        (onLine x (z.im-Y)) (onLine r (z.im+Y)) ?_
      · simpa [onLine,sub_eq_add_neg] using H
      · intro w hw
        have hwre := hw.1
        change w.re∈Set.uIcc (onLine x (z.im-Y)).re (onLine r (z.im+Y)).re at hwre
        simp only [onLine_re, uIcc_of_le (hz.trans hr).le] at hwre
        exact (hQa _ (hx.trans hwre.1)).differentiableWithinAt
    have H := tendsto_nhds_unique (ht.congr' he)
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:F)) atTop (𝓝 0))
    rw [sub_self,zero_add,sub_eq_zero] at H
    have H' := (smul_right_injective F Complex.I_ne_zero) H
    rw [neg_smul] at H'
    calc
      S r-S x = (S r-Real.pi • V z) - (S x + Real.pi • V z) +
          (Real.pi • V z + Real.pi • V z) := by abel
      _ = (2*Real.pi:ℝ) • V z := by
        rw [H', two_mul, add_smul]
        abel
  have hsR : Tendsto S atTop (𝓝 (0:F)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    let T := (16*A)*(∫ y : ℝ,1/(1+‖y‖)^4)
    have hlim : Tendsto (fun r : ℝ => T/(r-z.re)) atTop (𝓝 0) := by
      have H : Tendsto (fun r : ℝ => r-z.re) atTop atTop := by
        apply tendsto_atTop.2
        intro b
        filter_upwards [eventually_ge_atTop (b+z.re)] with r hr
        linarith
      simpa only [div_eq_mul_inv,mul_zero] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp H)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop a,eventually_ge_atTop (max 1 R),eventually_gt_atTop z.re] with
      r har hR₁ hr
    calc
      _ ≤ ∫ y : ℝ, ‖(onLine r y-z)⁻¹ • V (onLine r y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, ((16*A)/(r-z.re))*(1/(1+‖y‖)^4) := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (integrable_line_weight.const_mul _)
        apply ae_of_all
        intro y
        have hn := hR₁.trans (norm_line_ge_re r y)
        have hd : r-z.re≤‖onLine r y-z‖ := by
          simpa [Complex.sub_re] using Complex.re_le_norm (onLine r y-z)
        dsimp only
        rw [norm_smul,norm_inv]
        have hh := mul_le_mul (inv_anti₀ (sub_pos.mpr hr) hd)
          (tail_weight hA h har ((le_max_right _ _).trans hn) ((le_max_left _ _).trans hn))
          (norm_nonneg _) (inv_nonneg.mpr (sub_pos.mpr hr).le)
        exact hh.trans_eq (by ring)
      _ = _ := by rw [integral_const_mul]; dsimp [T]; ring
  have hev : ∀ᶠ r : ℝ in atTop,S r = S x + (2*Real.pi:ℝ) • V z := by
    filter_upwards [eventually_gt_atTop z.re] with r hr
    exact (eq_add_of_sub_eq (hXY r hr)).trans (add_comm _ _)
  have H := tendsto_nhds_unique (hsR.congr' hev) tendsto_const_nhds
  have H' : (2*Real.pi:ℝ) • V z = -S x := by
    calc
      _ = (S x+(2*Real.pi:ℝ) • V z)-S x := by abel
      _ = _ := by rw [←H,zero_sub]
  rw [H',←integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by dsimp only; rw [←neg_smul,←inv_neg,neg_sub]

private theorem contour_vertical_continuous {a A R x : ℝ} {V : ℂ → F} (hA : 0≤A)
    (h : ∀ w,a≤w.re → R≤‖w‖ → ‖V w‖≤A/‖w‖^4) (hx : a≤x)
    (hc : Continuous (fun y => V (onLine x y))) : Continuous (contourVertical V x) := by
  obtain ⟨C,hC,hM⟩ := line_majorant hA h hx hc
  apply continuous_iff_continuousAt.mpr
  intro t
  let U := Real.exp (|x| * (|t|+1))*C
  apply continuousAt_of_dominated (bound := fun y : ℝ => U*(1/(1+‖y‖)^4))
  · apply Eventually.of_forall
    intro w
    apply Continuous.aestronglyMeasurable
    unfold contourInput
    exact ((Complex.continuous_exp.comp ((continuous_onLine x).mul continuous_const)).smul hc)
  · filter_upwards [Metric.ball_mem_nhds t zero_lt_one] with w hw
    apply ae_of_all
    intro y
    have hh : |w|≤ |t|+1 := by
      rw [Metric.mem_ball,Real.dist_eq] at hw
      have H := abs_add_le (w-t) t
      rw [sub_add_cancel] at H
      linarith
    have hax : x*w≤ |x| *(|t|+1) := by
      calc
        _ ≤ |x*w| := le_abs_self _
        _ = |x| * |w| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hh (abs_nonneg _)
    rw [contourInput_norm,onLine_re]
    have HH := mul_le_mul (Real.exp_le_exp.mpr hax) (hM y) (norm_nonneg _) (Real.exp_nonneg _)
    simpa only [U,mul_one_div,mul_div_assoc] using HH
  · exact integrable_line_weight.const_mul U
  · apply ae_of_all
    intro y
    exact (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
      continuous_const).continuousAt)

noncomputable def inverseContour (V : ℂ → F) (x t : ℝ) : F :=
  (2*Real.pi:ℝ)⁻¹ • contourVertical V x t

theorem actual_contour_inverse_basic {a A R : ℝ} {V : ℂ → F} (hA : 0≤A)
    (h : ∀ z,a≤z.re → R≤‖z‖ → ‖V z‖≤A/‖z‖^4)
    (hV : ∀ z,a≤z.re → AnalyticAt ℂ V z) :
    Continuous (inverseContour V a) ∧
    (∀ t<0, inverseContour V a t=0) ∧
    (∃ E≥0,∀ t, ‖inverseContour V a t‖≤E*Real.exp (a*t)) ∧
    (∀ z,a<z.re → (∫ t : ℝ in Ioi 0,Complex.exp (-z*(t:ℂ)) • inverseContour V a t) = V z) := by
  have hc : Continuous (fun y => V (onLine a y)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (hV _ (by simp)).continuousAt.comp (continuous_onLine a).continuousAt
  refine ⟨continuous_const.smul (contour_vertical_continuous hA h le_rfl hc),
    fun t ht => by simp [inverseContour,contour_vertical_causal hA h hV le_rfl ht],?_,?_⟩
  · obtain ⟨C,hC,hM⟩ := line_majorant hA h le_rfl hc
    let J := ∫ y : ℝ,1/(1+‖y‖)^4
    have hJ : 0≤J := integral_nonneg (by intro; positivity)
    refine ⟨(2*Real.pi:ℝ)⁻¹*C*J,by positivity,?_⟩
    intro t
    rw [inverseContour,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (contourVertical_norm_le hc hM) (by positivity)).trans_eq
      (by dsimp [J]; ring)
  · intro z hz
    simp only [inverseContour,smul_comm (Complex.exp _)]
    rw [integral_smul, contour_laplace_fubini hA h le_rfl hc z hz,
      ←actual_cauchy_line hA h hV le_rfl z hz, smul_smul,
      inv_mul_cancel₀ (by positivity : (2*Real.pi:ℝ)≠0),one_smul]

noncomputable def smoothShiftTerms (b : ℝ) (T : Fin 3 → F) (t : ℝ) : F :=
  ∑ k : Fin 3, (Complex.exp (-(b:ℂ)*(t:ℂ))*((t:ℂ)^k.val/(k.val.factorial:ℂ))) • T k

noncomputable def purePoleTerms (P : Finset ℂ) (D : P → F) (t : ℝ) : F :=
  ∑ p : P, Complex.exp (p.val*(t:ℂ)) • D p

noncomputable def vectorLaplace (f : ℝ → F) (z : ℂ) : F :=
  ∫ t : ℝ in Ioi 0,Complex.exp (-z*(t:ℂ)) • f t

private theorem vectorLaplace_integrable {f : ℝ → F} {M γ : ℝ}
    (hf : ContinuousOn f (Ioi 0)) (h : ∀ t>0, ‖f t‖≤M * Real.exp (-γ*t))
    (z : ℂ) (hz : 0<γ+z.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-z*(t:ℂ)) • f t) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (a := -(γ+z.re)) (by linarith) 0).const_mul M).mono' ?_ ?_
  · exact (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn).smul
      hf).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul,Complex.norm_exp]
    simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    have q := mul_le_mul_of_nonneg_left (h t ht) (Real.exp_nonneg (-z.re*t))
    rw [show -(γ+z.re)*t=-z.re*t+ -γ*t by ring,Real.exp_add]
    exact q.trans_eq (by ring)

private theorem shifted_term_point_bound {a b : ℝ} (hab : 0<a+b) (k : Nat) (t : ℝ) (ht : 0<t) :
    ‖Complex.exp (-(b:ℂ)*(t:ℂ))*((t:ℂ)^k/(k.factorial:ℂ))‖ ≤
      (a+b)⁻¹^k * Real.exp (a*t) := by
  rw [norm_mul,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  calc
    _ ≤ Real.exp (-b*t)*((a+b)⁻¹^k*Real.exp ((a+b)*t)) :=
      mul_le_mul_of_nonneg_left (contour_poly_decay (a+b) hab k t ht) (by positivity)
    _ = (a+b)⁻¹^k * (Real.exp (-b*t)*Real.exp ((a+b)*t)) := by ring
    _ = _ := by rw [←Real.exp_add,show -b*t+(a+b)*t=a*t by ring]

private theorem vectorLaplace_shifted {a b : ℝ} (hab : 0<a+b) (T : Fin 3 → F)
    (z : ℂ) (hz : a<z.re) :
    vectorLaplace (smoothShiftTerms b T) z = ∑ k : Fin 3, ((z+(b:ℂ))⁻¹)^(k.val+1) • T k := by
  unfold vectorLaplace smoothShiftTerms
  simp_rw [Finset.smul_sum]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro k _
    simp_rw [smul_smul]
    rw [integral_smul_const]
    change laplace (fun t => Complex.exp (-(b:ℂ)*(t:ℂ))*((t:ℂ)^k.val/(k.val.factorial:ℂ))) z • T k = _
    rw [contour_shifted_power_laplace z b (by linarith)]
  · intro k _
    apply vectorLaplace_integrable (M := (a+b)⁻¹^k.val * ‖T k‖) (γ := -a) (z := z)
    · exact (show Continuous (fun t : ℝ =>
        (Complex.exp (-(b:ℂ)*(t:ℂ))*((t:ℂ)^k.val/(k.val.factorial:ℂ))) • T k) by
        fun_prop).continuousOn
    · intro t ht
      rw [norm_smul,neg_neg]
      exact (mul_le_mul_of_nonneg_right (shifted_term_point_bound hab k.val t ht)
        (norm_nonneg _)).trans_eq (by ring)
    · linarith

private theorem vectorLaplace_poles (P : Finset ℂ) (D : P → F)
    (him : ∀ p : P,p.val.re=0) (z : ℂ) (hz : 0<z.re) :
    vectorLaplace (purePoleTerms P D) z = ∑ p : P, (z-p.val)⁻¹ • D p := by
  unfold vectorLaplace purePoleTerms
  simp_rw [Finset.smul_sum]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro p _
    simp_rw [smul_smul,←Complex.exp_add,←add_mul]
    rw [integral_smul_const,integral_exp_mul_complex_Ioi (by simp [him p,hz] :
      (-z+p.val).re<0)]
    simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div,one_div]
    rw [←inv_neg,neg_add,neg_neg,sub_eq_add_neg]
  · intro p _
    apply vectorLaplace_integrable (M := ‖D p‖) (γ := 0) (z := z)
    · exact (show Continuous (fun t : ℝ => Complex.exp (p.val*(t:ℂ)) • D p) by fun_prop).continuousOn
    · intro t ht
      simp [norm_smul,Complex.norm_exp,Complex.mul_re,him p]
    · simpa

theorem reconstruct_continuous_memory {a A R b : ℝ} {V : ℂ → F} (ha : a<0) (hA : 0≤A)
    (hab : 0<a+b) (h : ∀ z,a≤z.re → R≤‖z‖ → ‖V z‖≤A/‖z‖^4)
    (hV : ∀ z,a≤z.re → AnalyticAt ℂ V z) (T : Fin 3 → F)
    (P : Finset ℂ) (D : P → F) (him : ∀ p : P,p.val.re=0) :
    ∃ Kf K : ℝ → F,
      Continuous Kf ∧ Continuous K ∧
      (∀ t,Kf t = smoothShiftTerms b T t+inverseContour V a t) ∧
      (∀ t,K t = purePoleTerms P D t+Kf t) ∧
      (∃ E≥0,∀ t>0,‖Kf t‖≤E*Real.exp (a*t)) ∧
      (∀ z,0<z.re → vectorLaplace K z = V z +
        (∑ k : Fin 3, ((z+(b:ℂ))⁻¹)^(k.val+1) • T k) +
        ∑ p : P,(z-p.val)⁻¹ • D p) := by
  obtain ⟨hcont,hcausal,⟨C,hC,hcb⟩,htr⟩ := actual_contour_inverse_basic hA h hV
  let kf := fun t => smoothShiftTerms b T t+inverseContour V a t
  let q := purePoleTerms P D
  have hc₁ : Continuous (smoothShiftTerms b T) := by unfold smoothShiftTerms; fun_prop
  have hc₂ : Continuous q := by unfold q purePoleTerms; fun_prop
  let D₁ := ∑ k : Fin 3,(a+b)⁻¹^k.val*‖T k‖
  have hD₁ : 0≤D₁ := Finset.sum_nonneg fun _ _ => by positivity
  have h1 (t : ℝ) (ht : 0<t) : ‖smoothShiftTerms b T t‖≤D₁*Real.exp (a*t) := by
    unfold smoothShiftTerms D₁
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right (shifted_term_point_bound hab k.val t ht)
        (norm_nonneg _)).trans_eq (by ring)))
  have hkfb (t : ℝ) (ht : 0<t) : ‖kf t‖ ≤ (D₁+C)*Real.exp (a*t) := by
    exact (norm_add_le _ _).trans ((add_le_add (h1 t ht) (hcb t)).trans_eq (by ring))
  let D₂ := ∑ p : P,‖D p‖
  have h2 (t : ℝ) (_ : 0<t) : ‖q t‖ ≤ D₂*Real.exp (-(0:ℝ)*t) := by
    unfold q purePoleTerms D₂
    simpa [norm_smul,Complex.norm_exp,Complex.mul_re,him] using
      (norm_sum_le Finset.univ (fun p : P => Complex.exp (p.val*(t:ℂ)) • D p))
  refine ⟨kf,fun t => q t+kf t,hc₁.add hcont,hc₂.add (hc₁.add hcont),fun _ => rfl,fun _ => rfl,
    ⟨D₁+C,by linarith,hkfb⟩,?_⟩
  intro z hz
  have int₁ := vectorLaplace_integrable hc₁.continuousOn
    (fun t ht => by simpa using h1 t ht) z (show 0< -a+z.re by linarith)
  have int₂ := vectorLaplace_integrable hcont.continuousOn
    (fun t ht => by simpa using hcb t) z (show 0< -a+z.re by linarith)
  have int₃ := vectorLaplace_integrable hc₂.continuousOn h2 z (by simpa using hz)
  change vectorLaplace (fun t => q t + (smoothShiftTerms b T t+inverseContour V a t)) z = _
  unfold vectorLaplace
  simp_rw [smul_add]
  have hOuter := integral_add int₃ (int₁.add int₂)
  have hInner := integral_add int₁ int₂
  simp only [Pi.add_apply] at hOuter
  rw [hOuter,hInner]
  change vectorLaplace q z + (vectorLaplace (smoothShiftTerms b T) z +
    (∫ t : ℝ in Ioi 0, Complex.exp (-z*(t:ℂ)) • inverseContour V a t)) = _
  rw [vectorLaplace_poles P D him z hz,vectorLaplace_shifted hab T z (ha.trans hz),htr z (ha.trans hz)]
  abel

open scoped Matrix.Norms.Elementwise
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "Mat" => Matrix I I ℂ

/-- Theorem 5, §6.1: the actual (M.5) continuous kernel, with exponentially
decaying causal fast component and exact transform (M.2). -/
theorem actual_memory_bromwich (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hcontU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hcU : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (C : ℕ → ℝ → Mat) (M : ℕ → ℝ) (γ γ₀ b : ℝ)
    (hM : ∀ k,0≤M k) (hγ₀ : 0<γ₀) (hgap : γ₀<γ) (hb : γ₀<b)
    (hC0 : ∀ t i j, C 0 t i j=compressedEntry U J i j t)
    (hcont : ∀ k≤6,∀ i j,ContinuousOn (fun t => C k t i j) (Ici 0))
    (hd : ∀ k<6,∀ i j t,0<t → HasDerivAt (fun s => C k s i j) (C (k+1) t i j) t)
    (hdec : ∀ k≤6,∀ i j t,0<t → ‖C k t i j‖≤M k*Real.exp (-γ*t)) :
    ∃ (P : Finset ℂ) (η : ℝ) (R : P → ℂ → Mat) (T : Fin 3 → Mat)
      (V : ℂ → Mat) (Kf K : ℝ → Mat), 0<η ∧
      (∀ z,z∈P ↔ z.re=0 ∧ (actualG U J z).det=0) ∧
      (∀ p : P, (R p 0).PosSemidef ∧
        Set.range (R p 0).mulVec = {u | (actualG U J p.val).mulVec u=0}) ∧
      Continuous Kf ∧ Continuous K ∧
      (∀ t,Kf t = smoothShiftTerms b T t+inverseContour V (-η/2) t) ∧
      (∀ t,K t = purePoleTerms P (fun p => R p 0) t+Kf t) ∧
      (∃ E₀≥0,∀ t>0,‖Kf t‖≤E₀*Real.exp ((-η/2)*t)) ∧
      ∀ z,0<z.re → vectorLaplace K z = (actualG U J z)⁻¹-z • (1:Mat)+C 1 0 := by
  obtain ⟨P,η,R,B,T,A,R₀,hη,hηγ,hR₀,hP,hPSD,hB,hExact,hVa,hTail⟩ :=
    actual_memory_strip_fourth_order U J hcontU hcU hu h0 C M γ γ₀ b
      hM hγ₀ hgap hb hC0 hcont hd hdec
  let V := fun z => B z-∑ k : Fin 3,((z+(b:ℂ))⁻¹)^(k.val+1) • T k
  have ha : -η/2<0 := by linarith
  have hab : 0 < -η/2+b := by linarith
  have hV (z : ℂ) (hz : -η/2≤z.re) : AnalyticAt ℂ V z :=
    hVa z (by change -η<z.re; linarith)
  have hR (z : ℂ) (hz : -η/2≤z.re) (hr : R₀≤‖z‖) :
      ‖V z‖≤max 0 A/‖z‖^4 :=
    (hTail z (by linarith) hr).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨Kf,K,hKfc,hKc,hKdef,hKfdef,hexp,hL⟩ := reconstruct_continuous_memory ha
    (le_max_left 0 A) hab hR hV T P (fun p => R p 0)
    (fun p => ((hP p.val).mp p.property).1)
  refine ⟨P,η,R,T,V,Kf,K,hη,hP,hPSD,hKfc,hKc,hKdef,hKfdef,hexp,?_⟩
  intro z hz
  have hzP : z∉P := fun hh => (ne_of_gt hz) ((hP z).mp hh).1
  rw [hL z hz]
  dsimp only [V]
  rw [hExact z hzP]
  abel

#print axioms actual_memory_bromwich
end MZResidue
