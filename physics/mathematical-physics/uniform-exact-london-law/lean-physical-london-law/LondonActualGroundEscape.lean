import LondonActualGroundExactSquare
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 12000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

def londonExteriorCutoff (R:ℝ)(x:E):ℝ:=1-londonUpperCutoff (‖x‖^2/(20*R^2))

theorem actual_london_exterior_cutoff {R:ℝ}(hR:0<R):
    ContDiff ℝ 1 (londonExteriorCutoff R:E→ℝ) ∧
    (∀x:E,0≤londonExteriorCutoff R x ∧ londonExteriorCutoff R x≤1) ∧
    (∀x:E,‖x‖≤R→londonExteriorCutoff R x=0) ∧
    (∀x:E,2*R≤‖x‖→londonExteriorCutoff R x=1) ∧
    (∀x:E,‖londonAtomicGradient (londonExteriorCutoff R) x‖≤8/R):=by
  obtain ⟨hχ,hχ',hD,h0,h1,hin,hout,hdout,hdin,hb⟩:=actual_london_upper_cutoff_properties
  have hχcd:ContDiff ℝ 1 londonUpperCutoff:=by
    apply contDiff_one_iff_deriv.mpr
    exact ⟨fun t=>(hD t).differentiableAt,by rw [funext (fun t=>(hD t).deriv)];exact hχ'⟩
  have hcd:ContDiff ℝ 1 (londonExteriorCutoff R:E→ℝ):=
    contDiff_const.sub (hχcd.comp ((contDiff_norm_sq ℝ).div_const _))
  refine ⟨hcd,fun x=>⟨sub_nonneg.mpr (h1 _),by unfold londonExteriorCutoff; linarith only [h0 (‖x‖^2/(20*R^2))]⟩,?_,?_,?_⟩
  · intro x hx
    unfold londonExteriorCutoff
    rw [hin _ (by apply (div_le_iff₀ (by positivity)).2;nlinarith only [pow_le_pow_left₀ (norm_nonneg x) hx 2]),_root_.sub_self]
  · intro x hx
    unfold londonExteriorCutoff
    rw [hout _ (by apply (le_div_iff₀ (by positivity)).2;nlinarith only [pow_le_pow_left₀ (show 0≤2*R by positivity) hx 2]),sub_zero]
  · intro x
    let z:=‖x‖^2/(20*R^2)
    have H:HasFDerivAt (fun x:E=>‖x‖^2/(20*R^2)) (innerSL ℝ ((1/(10*R^2)) • x)) x:=by
      have H:=((hasFDerivAt_id x).norm_sq).mul_const ((20*R^2)⁻¹)
      convert H using 1
      ext v
      simp [real_inner_smul_left,real_inner_comm]
      field_simp [hR.ne']
      ring
    have HD:HasFDerivAt (londonExteriorCutoff R) (innerSL ℝ ((-(londonUpperCutoffDeriv z)/(10*R^2)) • x)) x:=by
      have Hd:=(hD z).comp_hasFDerivAt x H
      convert Hd.const_sub (1:ℝ) using 1
      ext v
      simp [real_inner_smul_left]
      ring
    have hgrad:londonAtomicGradient (londonExteriorCutoff R) x=(-(londonUpperCutoffDeriv z)/(10*R^2)) • x:=by
      have HE:=HD.unique ((london_atomic_gradient_actual (londonExteriorCutoff R) hcd).2 x)
      exact (InnerProductSpace.toDual ℝ E).injective HE.symm
    rw [hgrad,norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (by positivity : 0≤10*R^2)]
    by_cases hx:‖x‖≤2*R
    · have H0:|londonUpperCutoffDeriv z|/(10*R^2)≤40/(10*R^2):=div_le_div_of_nonneg_right (hb z) (by positivity)
      calc
        _≤(40/(10*R^2))*‖x‖:=mul_le_mul_of_nonneg_right H0 (norm_nonneg x)
        _≤(40/(10*R^2))*(2*R):=mul_le_mul_of_nonneg_left hx (by positivity)
        _=8/R:=by field_simp [hR.ne'];ring
    · have hz:1/10≤z:=by
        unfold z
        apply (le_div_iff₀ (by positivity)).2
        nlinarith only [pow_le_pow_left₀ (show 0≤2*R by positivity) (le_of_not_ge hx) 2]
      rw [hdout _ hz,abs_zero,zero_div,zero_mul]
      positivity

theorem actual_london_ground_nonnegative
    (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (f:E→ℝ)(hf:ContDiff ℝ 1 f){R:ℝ}(hR:0<R)(hSupp:∀x,R≤‖x‖→f x=0):
    0≤londonAtomicForm μ b f:=by
  have H:=actual_london_ground_exact_square μ hDim b f hf hR hSupp
  have hI:0≤(∫x:E,‖londonAtomicGradient f x+f x•londonGroundRadial x‖^2 ∂μ):=integral_nonneg (fun _=>sq_nonneg _)
  linarith only [H,hI]

lemma london_ground_product_gradient (η f:E→ℝ)(hη:ContDiff ℝ 1 η)(hf:ContDiff ℝ 1 f)(x:E):
    londonAtomicGradient (η*f) x=η x•londonAtomicGradient f x+f x•londonAtomicGradient η x:=by
  have H:=((london_atomic_gradient_actual η hη).2 x).mul ((london_atomic_gradient_actual f hf).2 x)
  have HH:HasFDerivAt (η*f) (innerSL ℝ (η x•londonAtomicGradient f x+f x•londonAtomicGradient η x)) x:=by
    convert H using 1
    ext v
    simp [real_inner_smul_left]
  exact (InnerProductSpace.toDual ℝ E).injective (((london_atomic_gradient_actual (η*f) (hη.mul hf)).2 x).unique HH)

lemma london_ground_radial_norm_le (x:E):‖londonGroundRadial x‖≤1:=by
  unfold londonGroundRadial
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
  by_cases hx:x=0
  · simp [hx]
  rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

lemma london_ground_square_integrable (f:E→ℝ)(hf:ContDiff ℝ 1 f)
    {T:ℝ}(hT:0<T)(hSupp:∀x,T≤‖x‖→f x=0):
    Integrable (fun x:E=>‖londonAtomicGradient f x+f x•londonGroundRadial x‖^2) μ:=by
  let V:=londonAtomicGradient f
  obtain ⟨hV,hD⟩:=london_atomic_gradient_actual f hf
  obtain ⟨hVS,_,_,_,_⟩:=actual_london_compact_test_gradient μ f V hV hD hT hSupp
  have hV2:Integrable (fun x:E=>‖V x‖^2) μ:=actual_london_compact_scalar_integrable μ _ (hV.norm.pow 2)
    (fun x hx=>by rw [hVS x hx,norm_zero,zero_pow (by norm_num:2≠0)])
  have hF2:Integrable (fun x:E=>(f x)^2) μ:=actual_london_compact_scalar_integrable μ _ (hf.continuous.pow 2)
    (fun x hx=>by rw [hSupp x hx,zero_pow (by norm_num:2≠0)])
  apply ((hV2.const_mul 2).add (hF2.const_mul 2)).mono'
  · have hA:Measurable (londonGroundRadial:E→E):=continuous_norm.measurable.inv.smul measurable_id
    exact ((hV.measurable.add (hf.continuous.measurable.smul hA)).norm.pow_const 2).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hA:‖f x•londonGroundRadial x‖≤|f x|:=by
    rw [norm_smul,Real.norm_eq_abs]
    simpa using (mul_le_mul_of_nonneg_left (london_ground_radial_norm_le x) (abs_nonneg (f x)))
  have H:=pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le (V x) (f x•londonGroundRadial x)).trans (add_le_add_left hA _)) 2
  change _≤2*‖V x‖^2+2*(f x)^2
  nlinarith only [H,sq_nonneg (‖V x‖-|f x|),sq_abs (f x)]

/-- Quantitative exclusion of mass escaping to infinity for arbitrary
compact C¹ hydrogen orbitals. This is independent of any spectral gap. -/
theorem actual_london_ground_mass_tightness
    (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (f:E→ℝ)(hf:ContDiff ℝ 1 f){T R:ℝ}(hT:0<T)(hR:4≤R)(hSupp:∀x,T≤‖x‖→f x=0):
    (∫x in {x:E | 2*R≤‖x‖},(f x)^2 ∂μ)≤
      8*londonAtomicForm μ b f+256/R^2*(∫x:E,(f x)^2 ∂μ):=by
  have hR0:0<R:=by linarith
  let η:E→ℝ:=londonExteriorCutoff R
  let u:=η*f
  obtain ⟨hη,hRange,hIn,hOut,hGrad⟩:=actual_london_exterior_cutoff (E:=E) hR0
  have hu:ContDiff ℝ 1 u:=hη.mul hf
  have huS:∀x:E,T≤‖x‖→u x=0:=fun x hx=>by simp [u,hSupp x hx]
  have hUs:=actual_london_ground_exact_square μ hDim b u hu hT huS
  have hFs:=actual_london_ground_exact_square μ hDim b f hf hT hSupp
  let A:=fun g:E→ℝ=>fun x:E=>londonAtomicGradient g x+g x•londonGroundRadial x
  have hUi:=london_ground_square_integrable μ u hu hT huS
  have hFi:=london_ground_square_integrable μ f hf hT hSupp
  have hF2:Integrable (fun x:E=>(f x)^2) μ:=(london_atomic_smooth_compact_integrable μ hDim b f hf hT hSupp).1
  have hUp:(∫x:E,‖A u x‖^2 ∂μ)≤∫x:E,2*‖A f x‖^2+2*(8/R)^2*(f x)^2 ∂μ:=by
    apply integral_mono hUi ((hFi.const_mul 2).add (hF2.const_mul (2*(8/R)^2)))
    intro x
    have hG:=london_ground_product_gradient η f hη hf x
    have hU:A u x=η x•A f x+f x•londonAtomicGradient η x:=by
      unfold A u
      rw [hG,smul_add,smul_smul,Pi.mul_apply]
      abel
    change ‖A u x‖^2≤2*‖A f x‖^2+2*(8/R)^2*(f x)^2
    rw [hU]
    have ha:‖η x•A f x‖≤‖A f x‖:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hRange x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hRange x).2
    have hb:‖f x•londonAtomicGradient η x‖≤|f x| *(8/R):=by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hGrad x) (abs_nonneg _)
    have H:=pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le (η x•A f x) (f x•londonAtomicGradient η x)).trans (add_le_add ha hb)) 2
    nlinarith only [H,sq_nonneg (‖A f x‖ - |f x| *(8/R)),sq_abs (f x)]
  rw [integral_add (hFi.const_mul 2) (hF2.const_mul (2*(8/R)^2)),integral_const_mul,integral_const_mul] at hUp
  change (∫x:E,‖A u x‖^2 ∂μ)=2*londonAtomicForm μ b u at hUs
  change (∫x:E,‖A f x‖^2 ∂μ)=2*londonAtomicForm μ b f at hFs
  rw [hUs,hFs] at hUp
  have hUform:Integrable (londonAtomicFormDensity b u) μ:=(london_atomic_smooth_compact_integrable μ hDim b u hu hT huS).2
  let C:={x:E | 2*R≤‖x‖}
  have hC:MeasurableSet C:=measurableSet_le measurable_const continuous_norm.measurable
  have hLo:(∫x:E,C.indicator (fun x=>(f x)^2/4) x ∂μ)≤londonAtomicForm μ b u:=by
    unfold londonAtomicForm
    apply integral_mono ((hF2.div_const 4).indicator hC) hUform
    intro x
    rw [london_atomic_density_gradient b u hu x]
    have hP:(1-2*‖x‖⁻¹)*(u x)^2≥0:=by
      by_cases hi:‖x‖≤R
      · simp [u,η,hIn x hi]
      · have hr:0<‖x‖:=lt_trans hR0 (lt_of_not_ge hi)
        have hInv:‖x‖⁻¹≤1/2:=by rw [←one_div];apply (div_le_iff₀ hr).2;linarith only [hR,lt_of_not_ge hi]
        exact mul_nonneg (by linarith) (sq_nonneg _)
    by_cases hx:x∈C
    · rw [indicator_of_mem hx]
      have hr:2*R≤‖x‖:=hx
      have hNorm:0<‖x‖:=by linarith only [hR0,hr]
      have hInv:‖x‖⁻¹≤1/4:=by rw [←one_div];apply (div_le_iff₀ hNorm).2;linarith only [hR,hr]
      have H:(u x)^2=(f x)^2:=by simp [u,η,hOut x hr]
      rw [H]
      have HP:=mul_le_mul_of_nonneg_right (show 1/2≤(1-2*‖x‖⁻¹) by linarith) (sq_nonneg (f x))
      linarith only [HP,sq_nonneg ‖londonAtomicGradient u x‖]
    · rw [indicator_of_notMem hx]
      positivity
  rw [integral_indicator hC,integral_div] at hLo
  change (∫x in C,(f x)^2 ∂μ)/4≤_ at hLo
  have H:(∫x in C,(f x)^2 ∂μ)≤8*londonAtomicForm μ b f+256/R^2*(∫x:E,(f x)^2 ∂μ):=by
    have HE:256/R^2=4*(8/R)^2:=by field_simp [hR0.ne'];ring
    rw [HE]
    linarith only [hLo,hUp]
  exact H

#print axioms actual_london_exterior_cutoff
#print axioms actual_london_ground_mass_tightness
end
end LondonLower
