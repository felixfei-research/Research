import LondonActualBallPoincare
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 16000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

def londonGroundTransform (δ:ℝ)(f:E→ℝ)(x:E):ℝ:=
  Real.exp (Real.sqrt (δ^2+‖x‖^2))*f x

lemma london_ground_transform_cd {δ:ℝ}(hδ:0<δ)(f:E→ℝ)(hf:ContDiff ℝ 1 f):
    ContDiff ℝ 1 (londonGroundTransform δ f):=by
  unfold londonGroundTransform
  have H:ContDiff ℝ 1 (fun x:E=>δ^2+‖x‖^2):=contDiff_const.add (contDiff_norm_sq ℝ)
  exact (Real.contDiff_exp.comp (H.sqrt (fun x=>by positivity))).mul hf

lemma london_ground_transform_gradient {δ:ℝ}(hδ:0<δ)(f:E→ℝ)(hf:ContDiff ℝ 1 f)(x:E):
    londonAtomicGradient (londonGroundTransform δ f) x=
      Real.exp (Real.sqrt (δ^2+‖x‖^2)) • (londonAtomicGradient f x+f x•londonGroundField δ x):=by
  let S:=Real.sqrt (δ^2+‖x‖^2)
  have hS:0<δ^2+‖x‖^2:=by positivity
  have H:=(((hasFDerivAt_id x).norm_sq).const_add (δ^2)).sqrt hS.ne'
  have hD:HasFDerivAt (fun x:E=>Real.sqrt (δ^2+‖x‖^2)) (innerSL ℝ (londonGroundField δ x)) x:=by
    convert H using 1
    ext v
    unfold londonGroundField londonRegK londonSoftCoulomb
    simp [real_inner_smul_left]
    field_simp [Real.sqrt_ne_zero'.mpr hS]
  have he:= (Real.hasDerivAt_exp S).comp_hasFDerivAt x hD
  have hProd:= he.mul ((london_atomic_gradient_actual f hf).2 x)
  have hDer:HasFDerivAt (londonGroundTransform δ f) (innerSL ℝ (Real.exp S • (londonAtomicGradient f x+f x•londonGroundField δ x))) x:=by
    convert hProd using 1
    ext v
    simp [real_inner_smul_left,inner_add_left]
    ring
  exact (InnerProductSpace.toDual ℝ E).injective (((london_atomic_gradient_actual (londonGroundTransform δ f) (london_ground_transform_cd hδ f hf)).2 x).unique hDer)

lemma london_ground_regular_field_limit (x:E)(hx:x≠0):
  Tendsto (fun n:ℕ=>londonGroundField (1/((n:ℝ)+1)) x) atTop (𝓝 (londonGroundRadial x)):=by
  have H:=(actual_london_soft_newton_limit (0:E) x hx).1
  have HK:Tendsto (fun n:ℕ=>londonRegK (1/((n:ℝ)+1)) x) atTop (𝓝 ‖x‖⁻¹):=by simpa [londonRegK,londonCoulombKernel] using H
  exact HK.smul_const x

lemma london_ground_transform_limit (f:E→ℝ)(x:E):
    Tendsto (fun n:ℕ=>londonGroundTransform (1/((n:ℝ)+1)) f x) atTop (𝓝 (Real.exp ‖x‖*f x)):=by
  have hS:Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) atTop (𝓝 (0:ℝ)):=tendsto_one_div_add_atTop_nhds_zero_nat
  have HH:=((hS.pow 2).add_const (‖x‖^2)).sqrt
  have H:=(Real.continuous_exp.continuousAt.tendsto.comp HH).mul_const (f x)
  convert H using 1
  norm_num [Real.sqrt_sq (norm_nonneg x)]

/-- Actual compact-ball L² proximity to the physical hydrogen ground
orbital, controlled directly by the global Coulomb form. Smooth cusp
regularization is removed by literal dominated convergence. -/
theorem actual_london_ground_local_approx
    (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)(f:E→ℝ)(hf:ContDiff ℝ 1 f)
    {R T:ℝ}(hR:0<R)(hT:0<T)(hSupp:∀x,T≤‖x‖→f x=0):
    ∃c:ℝ,(∫x in closedBall (0:E) R,(f x-c*londonHydrogenRaw x)^2 ∂μ)≤
        32*R^2*Real.exp (2*R)*(londonAtomicForm μ b f):=by
  haveI:Nontrivial E:=nontrivial_of_finrank_pos (show 0<Module.finrank ℝ E by omega)
  let B:=closedBall (0:E) R
  let ν:=μ.restrict B
  haveI:IsFiniteMeasure ν:=⟨by unfold ν B;rw [Measure.restrict_apply MeasurableSet.univ,univ_inter];exact measure_closedBall_lt_top⟩
  let m:=μ.real B
  let δ:=fun n:ℕ=>1/((n:ℝ)+1)
  let g:=fun n:ℕ=>londonGroundTransform (δ n) f
  let gin:=fun x:E=>Real.exp ‖x‖*f x
  let c:=fun n:ℕ=>(∫x:E,g n x ∂ν)/m
  let cin:ℝ:=(∫x:E,gin x ∂ν)/m
  let V:=londonAtomicGradient f
  let A:=fun x:E=>V x+f x•londonGroundRadial x
  let h:=fun n:ℕ=>fun x:E=>‖londonAtomicGradient (g n) x‖^2
  let hin:=fun x:E=>Real.exp (2*‖x‖)*‖A x‖^2
  have hδ(n:ℕ):0<δ n:=by unfold δ;positivity
  have hδ1(n:ℕ):δ n≤1:=by unfold δ;exact (div_le_one (by positivity)).2 (by simp)
  have hCd(n:ℕ):ContDiff ℝ 1 (g n):=london_ground_transform_cd (hδ n) f hf
  have hGin:Continuous gin:=(Real.continuous_exp.comp continuous_norm).mul hf.continuous
  have hBc:IsCompact B:=isCompact_closedBall _ _
  have hBmeas:MeasurableSet B:=measurableSet_closedBall
  have hV:= (london_atomic_gradient_actual f hf).1
  have hFi:Integrable (fun x:E=>|f x|) ν:=hf.continuous.abs.continuousOn.integrableOn_compact hBc
  have hF2:Integrable (fun x:E=>(f x)^2) ν:=(hf.continuous.pow 2).continuousOn.integrableOn_compact hBc
  have hV2:Integrable (fun x:E=>‖V x‖^2) ν:=(hV.norm.pow 2).continuousOn.integrableOn_compact hBc
  have hAE:∀ᵐx:E ∂μ,x≠0:=by rw [ae_iff];simpa using (measure_singleton (μ:=μ) (0:E))
  have hAEν:∀ᵐ x:E ∂ν,x≠0:=ae_mono Measure.restrict_le_self hAE
  have hBae:∀ᵐ x:E ∂ν,x∈B:=ae_restrict_mem hBmeas
  have hExp(n:ℕ)(x:E)(hx:x∈B):Real.exp (Real.sqrt ((δ n)^2+‖x‖^2))≤Real.exp (R+1):=by
    have hr:‖x‖≤R:=by simpa [B,mem_closedBall,dist_zero_right] using hx
    apply Real.exp_le_exp.mpr
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith only [pow_le_pow_left₀ (hδ n).le (hδ1 n) 2,pow_le_pow_left₀ (norm_nonneg x) hr 2,hR]
  have hgM(n:ℕ):AEStronglyMeasurable (g n) ν:=(hCd n).continuous.aestronglyMeasurable
  have hgl:∀x:E,Tendsto (fun n:ℕ=>g n x) atTop (𝓝 (gin x)):=london_ground_transform_limit f
  have hgB:∀n:ℕ,∀ᵐ x:E ∂ν,‖g n x‖≤Real.exp (R+1)*|f x|:=by
    intro n
    filter_upwards [hBae] with x hx
    unfold g londonGroundTransform
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (hExp n x hx) (abs_nonneg _)
  have hTg:=tendsto_integral_of_dominated_convergence (fun x:E=>Real.exp (R+1)*|f x|) hgM (hFi.const_mul _) hgB (Eventually.of_forall hgl)
  have hTc:Tendsto c atTop (𝓝 cin):=hTg.div_const _
  let q:=fun n:ℕ=>fun x:E=>(g n x-c n)^2
  let qin:=fun x:E=>(gin x-cin)^2
  have hqMeas(n:ℕ):AEStronglyMeasurable (q n) ν:=(((hCd n).continuous.sub continuous_const).pow 2).aestronglyMeasurable
  have hqLim:∀x:E,Tendsto (fun n:ℕ=>q n x) atTop (𝓝 (qin x)):=fun x=>((hgl x).sub hTc).pow 2
  have hCbound:∃C:ℝ,0≤C ∧ ∀n:ℕ,|c n|≤C:=by
    let C:=Real.exp (R+1)*(∫x:E,|f x| ∂ν)/|m|
    have hC0:0≤C:=div_nonneg (mul_nonneg (Real.exp_pos _).le (integral_nonneg (fun _=>abs_nonneg _))) (abs_nonneg _)
    refine ⟨C,hC0,?_⟩
    intro n
    have hgi:Integrable (g n) ν:=(hCd n).continuous.continuousOn.integrableOn_compact hBc
    have HB:=integral_mono_ae hgi.norm (hFi.const_mul (Real.exp (R+1))) (hgB n)
    rw [integral_const_mul] at HB
    have HC:=norm_integral_le_integral_norm (f:=g n) (μ:=ν)
    unfold c C
    rw [abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    exact (by simpa [Real.norm_eq_abs] using HC : |∫x:E,g n x ∂ν|≤∫x:E,‖g n x‖ ∂ν).trans HB
  obtain ⟨C,hC0,hCb⟩:=hCbound
  have hqBd:∀n:ℕ,∀ᵐ x:E ∂ν,‖q n x‖≤2*(Real.exp (R+1))^2*(f x)^2+2*C^2:=by
    intro n
    filter_upwards [hgB n] with x hx
    have hT:|g n x-c n|≤Real.exp (R+1)*|f x|+C:=by
      have H:=abs_add_le (g n x) (-(c n))
      rw [←sub_eq_add_neg,abs_neg] at H
      exact H.trans (add_le_add (by simpa [Real.norm_eq_abs] using hx) (hCb n))
    have HH:=pow_le_pow_left₀ (abs_nonneg _) hT 2
    unfold q
    rw [sq_abs] at HH
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith only [HH,sq_nonneg (Real.exp (R+1)*|f x| - C),sq_abs (f x)]
  have hTq:=tendsto_integral_of_dominated_convergence _ hqMeas ((hF2.const_mul _).add (integrable_const _)) hqBd (Eventually.of_forall hqLim)
  have hhMeas(n:ℕ):AEStronglyMeasurable (h n) ν:=((london_atomic_gradient_actual (g n) (hCd n)).1.norm.pow 2).aestronglyMeasurable
  have hhLim:∀ᵐ x:E ∂ν,Tendsto (fun n:ℕ=>h n x) atTop (𝓝 (hin x)):=by
    filter_upwards [hAEν] with x hx
    have hK:=london_ground_regular_field_limit x hx
    have hA:Tendsto (fun n:ℕ=>V x+f x•londonGroundField (δ n) x) atTop (𝓝 (A x)):=tendsto_const_nhds.add (hK.const_smul (f x))
    have hS:Tendsto δ atTop (𝓝 (0:ℝ)):=tendsto_one_div_add_atTop_nhds_zero_nat
    have hE:=Real.continuous_exp.continuousAt.tendsto.comp (((hS.pow 2).add_const (‖x‖^2)).sqrt)
    have hL: Tendsto (fun n:ℕ=>Real.exp (Real.sqrt ((δ n)^2+‖x‖^2))) atTop (𝓝 (Real.exp ‖x‖)):=by
      convert hE using 1
      norm_num [Real.sqrt_sq (norm_nonneg x)]
    have H:=(hL.smul hA).norm.pow 2
    convert H using 1
    · funext n;unfold h g;rw [london_ground_transform_gradient (hδ n) f hf]
    · unfold hin A
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le,mul_pow,←Real.exp_nat_mul]
      norm_num
  have hhBd:∀n:ℕ,∀ᵐ x:E ∂ν,‖h n x‖≤(Real.exp (R+1))^2*(2*‖V x‖^2+2*(f x)^2):=by
    intro n
    filter_upwards [hBae] with x hx
    have hK:=london_reg_k_basic (hδ n) x
    have hField:‖londonGroundField (δ n) x‖≤1:=by unfold londonGroundField;rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hK.1];exact hK.2
    have HS:‖f x•londonGroundField (δ n) x‖≤|f x|:=by
      rw [norm_smul,Real.norm_eq_abs];simpa using (mul_le_mul_of_nonneg_left hField (abs_nonneg _))
    have H:=pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le (V x) (f x•londonGroundField (δ n) x)).trans (add_le_add_left HS _)) 2
    have HH:‖V x+f x•londonGroundField (δ n) x‖^2≤2*‖V x‖^2+2*(f x)^2:=by
      nlinarith only [H,sq_nonneg (‖V x‖-|f x|),sq_abs (f x)]
    unfold h g
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),london_ground_transform_gradient (hδ n) f hf,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le,mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le (hExp n x hx) 2) HH (sq_nonneg _) (sq_nonneg _)
  have hTh:=tendsto_integral_of_dominated_convergence _ hhMeas (((hV2.const_mul 2).add (hF2.const_mul 2)).const_mul _) hhBd hhLim
  have hPn(n:ℕ):(∫x:E,q n x ∂ν)≤16*R^2*(∫x:E,h n x ∂ν):=actual_london_ball_poincare μ hDim (g n) (hCd n) hR
  have HP: (∫x:E,qin x ∂ν)≤16*R^2*(∫x:E,hin x ∂ν):=le_of_tendsto_of_tendsto hTq (hTh.const_mul _) (Eventually.of_forall hPn)
  have hSq:=london_ground_square_integrable μ f hf hT hSupp
  have hSi:=hSq.mono_measure (Measure.restrict_le_self (s:=B))
  have hHini:Integrable hin ν:=by
    have hM:Measurable A:=hV.measurable.add (hf.continuous.measurable.smul (continuous_norm.measurable.inv.smul measurable_id))
    apply (hSi.const_mul (Real.exp (2*R))).mono'
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).measurable.mul (hM.norm.pow_const 2)).aestronglyMeasurable
    filter_upwards [hBae] with x hx
    have hr:‖x‖≤R:=by simpa [B,mem_closedBall,dist_zero_right] using hx
    unfold hin
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _)
  have hHbound:(∫x:E,hin x ∂ν)≤Real.exp (2*R)*(2*londonAtomicForm μ b f):=by
    have H:(∫x:E,hin x ∂ν)≤∫x:E,Real.exp (2*R)*‖A x‖^2 ∂ν:=by
      apply integral_mono_ae hHini (hSi.const_mul _)
      filter_upwards [hBae] with x hx
      have hr:‖x‖≤R:=by simpa [B,mem_closedBall,dist_zero_right] using hx
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _)
    rw [integral_const_mul] at H
    have HH:=integral_mono_measure (Measure.restrict_le_self (s:=B)) (Eventually.of_forall (fun x:E=>sq_nonneg ‖A x‖)) hSq
    have HF:=actual_london_ground_exact_square μ hDim b f hf hT hSupp
    exact H.trans (mul_le_mul_of_nonneg_left (HH.trans_eq HF) (Real.exp_pos _).le)
  refine ⟨cin,?_⟩
  have hqi:Integrable qin ν:=((hGin.sub continuous_const).pow 2).continuousOn.integrableOn_compact hBc
  have hErr:Integrable (fun x:E=>(f x-cin*londonHydrogenRaw x)^2) ν:=
    ((hf.continuous.sub (continuous_const.mul (Real.continuous_exp.comp continuous_norm.neg))).pow 2).continuousOn.integrableOn_compact hBc
  have HE: (∫x:E,(f x-cin*londonHydrogenRaw x)^2 ∂ν)≤∫x:E,qin x ∂ν:=by
    apply integral_mono hErr hqi
    intro x
    have he: f x-cin*londonHydrogenRaw x=Real.exp (-‖x‖)*(gin x-cin):=by
      unfold londonHydrogenRaw gin
      have hEE:Real.exp (-‖x‖)*Real.exp ‖x‖=1:=by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
      linear_combination -(f x)*hEE
    change (f x-cin*londonHydrogenRaw x)^2≤(gin x-cin)^2
    rw [he,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      have H:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg x))
      simpa using pow_le_pow_left₀ (Real.exp_pos _).le H 2)
  have HH:=mul_le_mul_of_nonneg_left hHbound (show 0≤16*R^2 by positivity)
  calc
    _≤_:=HE.trans (HP.trans HH)
    _=_:=by ring

#print axioms actual_london_ground_local_approx
end
end LondonLower
