import LondonActualOddGapLimit
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 9000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- Genuine sharp 3/8 atomic Coulomb gap for tests vanishing on any
plane through the nucleus (in particular Cartesian-odd waves).
All singular terms are resolved by the actual p-orbital factorization
and dominated convergence. No gap or spectral input remains. -/
theorem actual_london_hydrogen_plane_odd_gap
    (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)(e:E)(he:‖e‖=1)
    (f:E→ℝ)(V:E→E)(hf:Continuous f)(hV:Continuous V)
    (hDeriv:∀x,HasFDerivAt f (innerSL ℝ (V x)) x)
    {R:ℝ}(hR:0<R)(hSupp:∀x,R≤‖x‖→f x=0)
    (hPlane:∀x:E,inner ℝ e x=0→f x=0):
    (3/8:ℝ)*(∫x:E,(f x)^2 ∂μ)≤londonAtomicForm μ b f:=by
  obtain ⟨hVS,_,B,hB,hVB⟩:=actual_london_compact_test_gradient μ f V hV hDeriv hR hSupp
  have hLip:LipschitzWith (⟨B,hB⟩:NNReal) f:=by
    apply lipschitzWith_of_nnnorm_fderiv_le (fun v=>(hDeriv v).differentiableAt)
    intro v
    rw [show fderiv ℝ f v=innerSL ℝ (V v) from (hDeriv v).fderiv]
    exact_mod_cast (show ‖innerSL ℝ (V v)‖≤B by rw [innerSL_apply_norm];exact hVB v)
  have hF:∀x:E,|f x|≤B*|inner ℝ e x|:=by
    intro x
    let t:=inner ℝ e x
    let y:=x-t•e
    have hy:inner ℝ e y=0:=by
      unfold y
      rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,mul_one]
      unfold t;ring
    have H:=hLip.norm_sub_le x y
    rw [hPlane y hy,sub_zero,Real.norm_eq_abs,show x-y=t•e by unfold y;abel,norm_smul,Real.norm_eq_abs,he,mul_one] at H
    exact H
  have hF2:∀x:E,(f x)^2≤B^2*‖x‖^2:=by
    intro x
    have H:|inner ℝ e x|≤‖x‖:=by simpa [he] using abs_real_inner_le_norm e x
    have H2:=pow_le_pow_left₀ (abs_nonneg (f x)) ((hF x).trans (mul_le_mul_of_nonneg_left H hB)) 2
    rwa [mul_pow,sq_abs] at H2
  let F:=fun n:ℕ=>fun x:E=>‖V x‖^2+londonOddGapPotential (1/((n:ℝ)+1)) e x*(f x)^2
  let FInf:=fun x:E=>‖V x‖^2+(1/4-2*‖x‖⁻¹)*(f x)^2
  let C:=B^2+B^2*(R+1)^2/4+3*B^2*(R+1)+B^2
  have hC:0≤C:=by unfold C;positivity
  let T:=closedBall (0:E) (R+1)
  let bd:=T.indicator (fun _ : E=>C)
  have hBd:Integrable bd μ:=(integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const measure_closedBall_lt_top.ne (by finiteness))
  have hMeas:∀n:ℕ,AEStronglyMeasurable (F n) μ:=by
    intro n
    let δ:ℝ:=1/((n:ℝ)+1)
    have hδ:0<δ:=by unfold δ;positivity
    have hK:Continuous (londonRegK δ:E→ℝ):=(actual_london_soft_newton_continuous hδ (0:E)).1
    have hN:∀x:E,δ^2+(inner ℝ e x)^2≠0:=fun x=>by positivity
    have hc:Continuous (fun x:E=>inner ℝ e x):=(innerSL ℝ e).continuous
    have hden:Continuous (fun x:E=>δ^2+(inner ℝ e x)^2):=continuous_const.add (hc.pow 2)
    have hA:Continuous (fun x:E=>londonRegK δ x*(inner ℝ e x)^2/(δ^2+(inner ℝ e x)^2)):= (hK.mul (hc.pow 2)).div hden hN
    have hQ:Continuous (fun x:E=>δ^2/(δ^2+(inner ℝ e x)^2)^2):=continuous_const.div (hden.pow 2) (fun x=>pow_ne_zero 2 (hN x))
    have hP:Continuous (londonOddGapPotential δ e):=by unfold londonOddGapPotential;fun_prop
    exact ((hV.norm.pow 2).add (hP.mul (hf.pow 2))).aestronglyMeasurable
  have hDom:∀n:ℕ,∀x:E,‖F n x‖≤bd x:=by
    intro n x
    by_cases hx:x∈T
    · have hr:‖x‖≤R+1:=by simpa [T,mem_closedBall,dist_zero_right] using hx
      have H:=actual_london_odd_gap_potential_dom (show 0<(1/((n:ℝ)+1)) by positivity) e x he (f x) B hB (hF x)
      have HV:=pow_le_pow_left₀ (norm_nonneg (V x)) (hVB x) 2
      have HR:=mul_le_mul_of_nonneg_left hr (show 0≤3*B^2 by positivity)
      have HF: (f x)^2≤B^2*(R+1)^2:=(hF2 x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hr 2) (sq_nonneg B))
      rw [show bd x=C by unfold bd;rw [indicator_of_mem hx]]
      unfold F C
      have HA:=norm_add_le (‖V x‖^2) (londonOddGapPotential (1/((n:ℝ)+1)) e x*(f x)^2)
      simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖V x‖)] at HA ⊢
      linarith only [HA,HV,HR,HF,H]
    · have hr:R+1≤‖x‖:=by
        exact le_of_not_ge (by simpa [T,mem_closedBall,dist_zero_right] using hx)
      rw [show bd x=0 by unfold bd;rw [indicator_of_notMem hx]]
      simp [F,hVS x hr,hSupp x (by linarith only [hr])]
  have hLim:∀x:E,Tendsto (fun n:ℕ=>F n x) atTop (𝓝 (FInf x)):=by
    intro x
    exact (actual_london_odd_gap_potential_limit e x (f x) (hPlane x)).const_add (‖V x‖^2)
  have hT:=tendsto_integral_of_dominated_convergence bd hMeas hBd (fun n=>Eventually.of_forall (hDom n)) (Eventually.of_forall hLim)
  have hFn:∀n:ℕ,0≤∫x:E,F n x ∂μ:=by
    intro n
    have H:=actual_london_odd_gap_regularized_square μ hDim b (show 0<(1/((n:ℝ)+1)) by positivity) e he f V hf hV hDeriv hR hSupp
    change _=∫x:E,F n x ∂μ at H
    rw [←H]
    exact integral_nonneg (fun _=>sq_nonneg _)
  have hInf:0≤∫x:E,FInf x ∂μ:=le_of_tendsto_of_tendsto tendsto_const_nhds hT (Eventually.of_forall hFn)
  have hInfDom:∀x:E,‖FInf x‖≤bd x:=by
    intro x;exact le_of_tendsto (hLim x).norm (Eventually.of_forall (fun n=>hDom n x))
  have hInfm:Measurable FInf:=by
    unfold FInf
    exact (hV.norm.pow 2).measurable.add ((measurable_const.sub (measurable_const.mul continuous_norm.measurable.inv)).mul (hf.pow 2).measurable)
  have hInfI:Integrable FInf μ:=hBd.mono' hInfm.aestronglyMeasurable (Eventually.of_forall hInfDom)
  have hfI:Integrable (fun x:E=>(f x)^2) μ:=actual_london_compact_scalar_integrable μ _ (hf.pow 2) (fun x hx=>by rw [hSupp x hx,zero_pow (by norm_num:2≠0)])
  have hId:∀x:E,londonAtomicFormDensity b f x=FInf x/2+(3/8)*(f x)^2:=by
    intro x
    unfold londonAtomicFormDensity FInf
    rw [london_atomic_slope_parseval b f x (hDeriv x).differentiableAt,(hDeriv x).fderiv,innerSL_apply_norm]
    ring
  unfold londonAtomicForm
  simp_rw [hId]
  have hHalf:Integrable (fun x:E=>FInf x/2) μ:=hInfI.div_const 2
  have hMass:Integrable (fun x:E=>(3/8:ℝ)*(f x)^2) μ:=hfI.const_mul _
  rw [integral_add hHalf hMass,integral_div,integral_const_mul]
  linarith

#print axioms actual_london_hydrogen_plane_odd_gap
end
end LondonLower
