import LondonActualGroundRegularSquare
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 12000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

def londonGroundRadial (x:E):E:=‖x‖⁻¹ • x

theorem actual_london_ground_exact_square
    (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (f:E→ℝ)(hf:ContDiff ℝ 1 f){R:ℝ}(hR:0<R)(hSupp:∀x,R≤‖x‖→f x=0):
    (∫x:E,‖londonAtomicGradient f x+f x•londonGroundRadial x‖^2 ∂μ)=2*londonAtomicForm μ b f:=by
  haveI:Nontrivial E:=nontrivial_of_finrank_pos (show 0<Module.finrank ℝ E by omega)
  let V:=londonAtomicGradient f
  obtain ⟨hV,hD⟩:=london_atomic_gradient_actual f hf
  obtain ⟨hVS,_,_,_,_⟩:=actual_london_compact_test_gradient μ f V hV hD hR hSupp
  have hV2:Integrable (fun x:E=>‖V x‖^2) μ:=actual_london_compact_scalar_integrable μ _ (hV.norm.pow 2)
    (fun x hx=>by rw [hVS x hx,norm_zero,zero_pow (by norm_num:2≠0)])
  have hF2:Integrable (fun x:E=>(f x)^2) μ:=actual_london_compact_scalar_integrable μ _ (hf.continuous.pow 2)
    (fun x hx=>by rw [hSupp x hx,zero_pow (by norm_num:2≠0)])
  have hCS:HasCompactSupport (fun x:E=>(f x)^2):=HasCompactSupport.intro (isCompact_closedBall (0:E) R) (fun x hx=>by
    have H: R≤‖x‖:=le_of_not_ge (by simpa [mem_closedBall,dist_zero_right] using hx)
    rw [hSupp x H,zero_pow (by norm_num:2≠0)])
  obtain ⟨B,_,hBd⟩:=london_continuous_compact_bound _ (hf.continuous.pow 2) hCS
  have H:=actual_london_shifted_coulomb_integrable μ hDim (fun x:E=>(f x)^2) (hf.continuous.pow 2) hBd (R:=R) (fun x hx=>by simp [hSupp x hx]) (0:E)
  have hPot:Integrable (fun x:E=>‖x‖⁻¹*(f x)^2) μ:=by simpa [londonCoulombKernel] using H
  let del:=fun n:ℕ=>1/((n:ℝ)+1)
  let L:=fun n:ℕ=>fun x:E=>‖V x+f x•londonGroundField (del n) x‖^2
  let Q:=fun n:ℕ=>fun x:E=>‖V x‖^2+londonGroundRegularPotential (del n) x*(f x)^2
  let Linf:=fun x:E=>‖V x+f x•londonGroundRadial x‖^2
  let Qinf:=fun x:E=>‖V x‖^2+(1-2*‖x‖⁻¹)*(f x)^2
  let ld:=fun x:E=>2*‖V x‖^2+2*(f x)^2
  let qd:=fun x:E=>‖V x‖^2+(f x)^2+4*(‖x‖⁻¹*(f x)^2)
  have hδ(n:ℕ):0<del n:=by unfold del;positivity
  have hLd:Integrable ld μ:=(hV2.const_mul 2).add (hF2.const_mul 2)
  have hQd:Integrable qd μ:=(hV2.add hF2).add (hPot.const_mul 4)
  have hAc(n:ℕ):Continuous (londonGroundField (del n):E→E):=by
    unfold londonGroundField
    exact ((actual_london_soft_newton_continuous (hδ n) (0:E)).1).smul continuous_id
  have hPc(n:ℕ):Continuous (londonGroundRegularPotential (del n):E→ℝ):=by
    have hK:Continuous (londonRegK (del n):E→ℝ):=(actual_london_soft_newton_continuous (hδ n) (0:E)).1
    unfold londonGroundRegularPotential
    fun_prop
  have hLM:∀n:ℕ,AEStronglyMeasurable (L n) μ:=fun n=>((hV.add (hf.continuous.smul (hAc n))).norm.pow 2).aestronglyMeasurable
  have hQM:∀n:ℕ,AEStronglyMeasurable (Q n) μ:=fun n=>((hV.norm.pow 2).add ((hPc n).mul (hf.continuous.pow 2))).aestronglyMeasurable
  have hAE:∀ᵐx:E ∂μ,x≠0:=by rw [ae_iff];simpa using (measure_singleton (μ:=μ) (0:E))
  have hLbd:∀n:ℕ,∀x:E,‖L n x‖≤ld x:=by
    intro n x
    have H:=london_reg_k_basic (hδ n) x
    have hA:‖londonGroundField (del n) x‖≤1:=by unfold londonGroundField;rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg H.1];exact H.2
    have HA:‖f x•londonGroundField (del n) x‖≤|f x|:=by
      rw [norm_smul,Real.norm_eq_abs]
      simpa using (mul_le_mul_of_nonneg_left hA (abs_nonneg (f x)))
    have Hsum:‖V x+f x•londonGroundField (del n) x‖≤‖V x‖+|f x|:=(norm_add_le _ _).trans (add_le_add_left HA _)
    have HS:=pow_le_pow_left₀ (norm_nonneg _) Hsum 2
    unfold L ld
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith only [HS,sq_nonneg (‖V x‖-|f x|),sq_abs (f x)]
  have hQbd:∀n:ℕ,∀ᵐ x:E ∂μ,‖Q n x‖≤qd x:=by
    intro n
    filter_upwards [hAE] with x hx
    let K:=londonRegK (del n) x
    let r:=‖x‖
    have hr:0<r:=norm_pos_iff.mpr hx
    have hK:0≤K ∧ K*r≤1:=london_reg_k_basic (hδ n) x
    have HK:K≤r⁻¹:=by rw [←one_div]; exact (le_div_iff₀ hr).2 hK.2
    have hKr:K^2*r^2≤1:=by simpa [mul_pow] using pow_le_pow_left₀ (mul_nonneg hK.1 hr.le) hK.2 2
    have hCube:K^3*r^2≤K:=by calc
      _=K*(K^2*r^2):=by ring
      _≤K*1:=mul_le_mul_of_nonneg_left hKr hK.1
      _=K:=mul_one _
    have hPA:|londonGroundRegularPotential (del n) x|≤1+4*r⁻¹:=by
      unfold londonGroundRegularPotential
      change |K^2*r^2-3*K+K^3*r^2|≤_
      have ha:=abs_add_le (K^2*r^2-3*K) (K^3*r^2)
      have hb: |K^2*r^2-3*K|≤|K^2*r^2|+|3*K|:=by convert (abs_add_le (K^2*r^2) (-(3*K))) using 1 <;> simp [sub_eq_add_neg]
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg hK.1 3) (sq_nonneg r))] at ha
      rw [abs_of_nonneg (by positivity:0≤K^2*r^2),abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤3) hK.1)] at hb
      linarith only [ha,hb,hKr,hCube,HK]
    have HH:=mul_le_mul_of_nonneg_right hPA (sq_nonneg (f x))
    have H0:=abs_add_le (‖V x‖^2) (londonGroundRegularPotential (del n) x*(f x)^2)
    rw [abs_of_nonneg (sq_nonneg ‖V x‖),abs_mul,abs_of_nonneg (sq_nonneg (f x))] at H0
    unfold Q qd
    rw [Real.norm_eq_abs]
    change |‖V x‖^2+londonGroundRegularPotential (del n) x*(f x)^2|≤‖V x‖^2+(f x)^2+4*(r⁻¹*(f x)^2)
    nlinarith only [H0,HH]
  have hKlim(x:E)(hx:x≠0):Tendsto (fun n:ℕ=>londonRegK (del n) x) atTop (𝓝 ‖x‖⁻¹):=by
    have H:=(actual_london_soft_newton_limit (0:E) x hx).1
    simpa [del,londonRegK,londonCoulombKernel] using H
  have hLlim:∀ᵐx:E ∂μ,Tendsto (fun n:ℕ=>L n x) atTop (𝓝 (Linf x)):=by
    filter_upwards [hAE] with x hx
    have H:=(hKlim x hx).smul_const x
    exact (tendsto_const_nhds.add (H.const_smul (f x))).norm.pow 2
  have hQlim:∀ᵐx:E ∂μ,Tendsto (fun n:ℕ=>Q n x) atTop (𝓝 (Qinf x)):=by
    filter_upwards [hAE] with x hx
    have hK:=hKlim x hx
    have hN:‖x‖≠0:=norm_ne_zero_iff.mpr hx
    have H:=((((hK.pow 2).mul_const (‖x‖^2)).sub (hK.const_mul 3)).add ((hK.pow 3).mul_const (‖x‖^2))).mul_const ((f x)^2)
    have HH:=H.const_add (‖V x‖^2)
    convert HH using 1
    unfold Qinf
    congr 1
    field_simp [hN]
    <;> ring
  have hTL:=tendsto_integral_of_dominated_convergence ld hLM hLd (fun n=>Eventually.of_forall (hLbd n)) hLlim
  have hTQ:=tendsto_integral_of_dominated_convergence qd hQM hQd hQbd hQlim
  have hEQ(n:ℕ):(∫x:E,L n x ∂μ)=∫x:E,Q n x ∂μ:=actual_london_ground_regularized_square μ hDim b (hδ n) f V hf.continuous hV hD hR hSupp
  have hI:(∫x:E,Linf x ∂μ)=∫x:E,Qinf x ∂μ:=tendsto_nhds_unique hTL (by simpa only [←hEQ] using hTQ)
  have Hform:=london_atomic_smooth_compact_integrable μ hDim b f hf hR hSupp
  have hQf:(∫x:E,Qinf x ∂μ)=2*londonAtomicForm μ b f:=by
    unfold londonAtomicForm
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [london_atomic_density_gradient b f hf x]
    unfold Qinf V
    ring
  exact hI.trans hQf

#print axioms actual_london_ground_exact_square
end
end LondonLower
