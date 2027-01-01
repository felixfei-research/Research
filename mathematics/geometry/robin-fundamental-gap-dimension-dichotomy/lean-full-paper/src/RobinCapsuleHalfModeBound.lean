import RobinCapsuleIntervalGroundTransform
import RobinCapsuleClassicalModes
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal Interval
namespace RobinFull
open RobinInterval
set_option maxHeartbeats 2500000
theorem cap_even_scalar_lower {β:ℝ} (hβ:0<β) {p:ℝ→ℝ} (hp:ContDiff ℝ 1 p):
    (evenRoot β)^2*capScalarMass 1 p≤capScalarForm 1 β p := by
  have hpos (x:ℝ) (hx:x∈Icc (-1:ℝ) 1):0<capEvenMode β x:=cap_even_mode_positive hβ hx
  have hB:=cap_even_mode_boundary hβ
  have H:=cap_scalar_ground_lower (show (-1:ℝ)<1 by norm_num) (cap_even_mode_smooth β) hpos hp (bl:=β) (br:=β)
    (by rw [hB.1,mul_div_cancel_right₀ _ (hpos _ (by norm_num)).ne',sub_self,zero_mul])
    (by rw [hB.2,mul_div_cancel_right₀ _ (hpos _ (by norm_num)).ne',add_neg_cancel,zero_mul])
  unfold capScalarMass capScalarForm
  have EE:(∫ x in Ioo (-1:ℝ) 1,-deriv (deriv (capEvenMode β)) x/capEvenMode β x*p x^2)=(evenRoot β)^2*(∫ x in Ioo (-1:ℝ) 1,p x^2):=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [cap_even_mode_ode]
    have hh:0<capEvenMode β x:=hpos x (Ioo_subset_Icc_self hx)
    field_simp [hh.ne']
  rw [EE] at H
  linarith
theorem cap_odd_half_lower {β:ℝ} (hβ:0<β) {p:ℝ→ℝ} (hp:ContDiff ℝ 1 p) (h0:p 0=0):
    (oddRoot β)^2*(∫ x in Ioo (0:ℝ) 1,p x^2)≤(∫ x in Ioo (0:ℝ) 1,(deriv p x)^2)+β*p 1^2 := by
  let r:=oddRoot β
  let f:=capOddMode β
  let η:=fun n:ℕ=>1/((n:ℝ)+1)
  have hη (n:ℕ):0<η n:=by unfold η;positivity
  have ht:Tendsto η atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let φ:=fun n x=>f x+η n
  have hf:=cap_odd_mode_smooth β
  have hφ (n:ℕ):ContDiff ℝ 2 (φ n):=hf.add contDiff_const
  have hf0 (x:ℝ) (hx:x∈Icc (0:ℝ) 1):0≤f x:=by
    by_cases h:x=0
    · subst x;simp [f,capOddMode]
    · exact (cap_odd_mode_positive hβ ⟨lt_of_le_of_ne hx.1 (Ne.symm h),hx.2⟩).le
  have hpos (n:ℕ) (x:ℝ) (hx:x∈Icc (0:ℝ) 1):0<φ n x:=add_pos_of_nonneg_of_pos (hf0 x hx) (hη n)
  have hD (n:ℕ):deriv (φ n)=deriv f:=by
    funext x;exact (((hf.differentiable (by norm_num) x).hasDerivAt).add_const (η n)).deriv
  have hO (x:ℝ):deriv (deriv f) x= -r^2*f x:=cap_odd_mode_ode β x
  have hB:= (cap_odd_mode_boundary hβ).2
  have HI (n:ℕ):(∫ x in Ioo (0:ℝ) 1,r^2*(f x/(φ n x))*p x^2)≤
      (∫ x in Ioo (0:ℝ) 1,(deriv p x)^2)+β*p 1^2:=by
    have H:=cap_scalar_ground_lower zero_lt_one (hφ n) (hpos n) hp (bl:=0) (br:=β)
      (by rw [h0,zero_pow (by norm_num:2≠0),mul_zero])
      (by
        rw [hD n]
        change 0≤(β+deriv f 1/φ n 1)*p 1^2
        apply mul_nonneg _ (sq_nonneg _)
        have E:deriv f 1= -β*f 1:=hB
        rw [E]
        apply (le_of_mul_le_mul_right _ (hpos n 1 (by norm_num)))
        rw [add_mul,div_mul_cancel₀ _ (hpos n 1 (by norm_num)).ne']
        unfold φ
        nlinarith [mul_nonneg hβ.le (hη n).le])
    rw [hD n] at H
    simp_rw [hO] at H
    have E:(∫ x in Ioo (0:ℝ) 1,-(-r^2*f x)/φ n x*p x^2)=∫ x in Ioo (0:ℝ) 1,r^2*(f x/φ n x)*p x^2:=by
      apply integral_congr_ae;exact ae_of_all _ fun x=>by ring
    rw [E] at H
    simpa using H
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  have hDom (n:ℕ):∀ᵐ x ∂μ,‖r^2*(f x/φ n x)*p x^2‖≤r^2*p x^2:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h0:=hf0 x (Ioo_subset_Icc_self hx)
    have h1:=hpos n x (Ioo_subset_Icc_self hx)
    have hrat:0≤f x/φ n x ∧ f x/φ n x≤1:=⟨div_nonneg h0 h1.le,(div_le_one h1).2 (by unfold φ;linarith [hη n])⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) hrat.2) (sq_nonneg _)
  have hI:Integrable (fun x=>r^2*p x^2) μ:=(continuous_const.mul (hp.continuous.pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hMeas (n:ℕ):AEStronglyMeasurable (fun x=>r^2*(f x/φ n x)*p x^2) μ:=by
    exact ((measurable_const.mul (hf.continuous.measurable.div (hφ n).continuous.measurable)).mul (hp.continuous.pow 2).measurable).aestronglyMeasurable
  have hLim:∀ᵐ x ∂μ,Tendsto (fun n=>r^2*(f x/φ n x)*p x^2) atTop (𝓝 (r^2*p x^2)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hfx:0<f x:=cap_odd_mode_positive hβ ⟨hx.1,hx.2.le⟩
    have H: Tendsto (fun n=>φ n x) atTop (𝓝 (f x)):=by simpa [φ] using (tendsto_const_nhds (x:=f x)).add ht
    have H':=((tendsto_const_nhds (x:=f x)).div H hfx.ne').const_mul (r^2) |>.mul_const (p x^2)
    simpa [hfx.ne'] using H'
  have HT:=tendsto_integral_of_dominated_convergence (fun x=>r^2*p x^2) hMeas hI hDom hLim
  have HFinal:=le_of_tendsto HT (Eventually.of_forall HI)
  rwa [integral_const_mul] at HFinal
#print axioms cap_even_scalar_lower
#print axioms cap_odd_half_lower
end RobinFull
