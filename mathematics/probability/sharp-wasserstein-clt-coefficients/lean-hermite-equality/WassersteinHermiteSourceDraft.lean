import WassersteinHermiteClassifierDraft

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace WassersteinHermite
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι]

def CubicTensor.sourcePolynomial (K : CubicTensor E) (b : OrthonormalBasis ι ℝ E) (x : E) : ℝ :=
  (K.cubic x-3*inner ℝ (K.traceIn b) x)/6

theorem gaussianShape_deriv (c : ℝ≥0) (x u : E) :
    dir (fun y=>(gaussianShape c y:ℝ)) u x = -(gaussianShape c x:ℝ)*inner ℝ x u := by
  have hs := (hasFDerivAt_id x).norm_sq
  have ht := (hs.const_smul (-1/2:ℝ)).exp.const_smul (c:ℝ)
  have he : (fun y : E=>(gaussianShape c y:ℝ)) = (c:ℝ) • (fun y => Real.exp ((-1/2:ℝ) • (‖id y‖^2))) := by
    funext y
    change (c:ℝ)*Real.exp (-(‖y‖^2)/2)=(c:ℝ)*Real.exp ((-1/2)*‖y‖^2)
    congr 2
    ring
  unfold dir
  rw [he]
  erw [ht.fderiv]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,innerSL_apply,smul_eq_mul,id_eq,gaussianShape,
    NNReal.coe_mul,NNReal.coe_mk]
  simp only [Pi.smul_apply,smul_eq_mul,nsmul_eq_mul]
  rw [show (-1/2:ℝ)*‖x‖^2= -(‖x‖^2)/2 by ring]
  norm_num
  ring

theorem CubicTensor.hermite_divergence_trace (K : CubicTensor E) (b : OrthonormalBasis ι ℝ E)
    (tr x : E) :
    (∑ i, inner ℝ (fderiv ℝ (K.hermiteField tr) x (b i)) (b i)) = inner ℝ (K.traceIn b) x / 3 := by
  simp only [(K.hermiteField_deriv tr x).fderiv,ContinuousLinearMap.smul_apply,
    real_inner_smul_left,K.leftMap_apply,K.inner_bilin,CubicTensor.traceIn,sum_inner]
  rw [←Finset.mul_sum]
  have he (i : ι) : K.form x (b i) (b i)=K.form (b i) (b i) x := by
    rw [K.symm12 x (b i) (b i),K.symm23 (b i) x (b i)]
  simp_rw [he]
  ring

theorem CubicTensor.hermite_source_pointwise (K : CubicTensor E) (b : OrthonormalBasis ι ℝ E)
    (c : ℝ≥0) (x : E) :
    (∑ i, dir (fun y=>(gaussianShape c y:ℝ)*inner ℝ (K.hermiteField (K.traceIn b) y) (b i)) (b i) x)=
      -(gaussianShape c x:ℝ)*K.sourcePolynomial b x := by
  let V := K.hermiteField (K.traceIn b)
  let ρ : E → ℝ := fun y=>gaussianShape c y
  have hρ : ContDiff ℝ 1 ρ := by
    change ContDiff ℝ 1 (fun x=>(c:ℝ)*Real.exp (-(‖x‖^2)/2))
    exact (((contDiff_id.norm_sq (𝕜:=ℝ)).neg.div_const 2).exp).const_smul (c:ℝ)
  have he (i : ι) : dir (fun y=>ρ y*inner ℝ (V y) (b i)) (b i) x =
      ρ x * inner ℝ (fderiv ℝ V x (b i)) (b i)+
        (-(ρ x)*inner ℝ x (b i))*inner ℝ (V x) (b i) := by
    have hv := (K.hermiteField_smooth (K.traceIn b) (m:=1)).differentiable (by norm_num) x
    have hd := ((hρ.differentiable (by norm_num) x).hasFDerivAt.mul
      (hv.hasFDerivAt.inner ℝ (hasFDerivAt_const (b i) x)))
    have h := gaussianShape_deriv c x (b i)
    change fderiv ℝ ρ x (b i) = _ at h
    unfold dir
    change HasFDerivAt (fun y => ρ y*inner ℝ (V y) (b i)) _ x at hd
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,ContinuousLinearMap.zero_apply,
      fderivInnerCLM_apply,inner_zero_right,zero_add,smul_eq_mul,h]
    simp only [V,ρ,neg_one_smul]
    ring
  change (∑ i, dir (fun y=>ρ y*inner ℝ (V y) (b i)) (b i) x) = _
  simp_rw [he,mul_assoc]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  rw [show (∑ i, inner ℝ x (b i)*inner ℝ (V x) (b i))=inner ℝ x (V x) by
    simp_rw [show ∀ i, inner ℝ (V x) (b i)=inner ℝ (b i) (V x) from fun i=>real_inner_comm _ _]
    exact b.sum_inner_mul_inner x (V x)]
  rw [K.hermite_divergence_trace b (K.traceIn b) x]
  unfold V CubicTensor.sourcePolynomial CubicTensor.hermiteField
  rw [show ∀ z : E, inner ℝ x z=inner ℝ z x from fun z=>real_inner_comm _ _]
  simp only [real_inner_smul_left,inner_sub_left,K.inner_bilin,CubicTensor.cubic]
  change ρ x*(inner ℝ (K.traceIn b) x / 3) + -ρ x *
    (1/6*(K.form x x x-inner ℝ (K.traceIn b) x)) =
    -ρ x*((K.form x x x-3*inner ℝ (K.traceIn b) x)/6)
  ring

set_option maxHeartbeats 2000000 in
theorem CubicTensor.hermite_actual_distributional_source (K : CubicTensor E) (b : OrthonormalBasis ι ℝ E)
    (c : ℝ≥0) (φ : E → ℝ) (hφ : SmoothTest φ) :
    (∫ x, fderiv ℝ φ x (K.hermiteField (K.traceIn b) x) ∂gaussianMeasure E c)=
      ∫ x, φ x*K.sourcePolynomial b x ∂gaussianMeasure E c := by
  let V := K.hermiteField (K.traceIn b)
  let ρ : E → ℝ := fun y=>gaussianShape c y
  let a (i : ι) (x : E) := ρ x * inner ℝ (V x) (b i)
  have hρ : ContDiff ℝ 1 ρ := by
    change ContDiff ℝ 1 (fun x=>(c:ℝ)*Real.exp (-(‖x‖^2)/2))
    exact (((contDiff_id.norm_sq (𝕜:=ℝ)).neg.div_const 2).exp).const_smul (c:ℝ)
  have hV := K.hermiteField_smooth (K.traceIn b) (m:=1)
  have ha (i : ι) : ContDiff ℝ 1 (a i) := hρ.mul (hV.inner ℝ contDiff_const)
  unfold gaussianMeasure
  rw [integral_withDensity_eq_integral_smul (gaussianShape_continuous c).measurable,
    integral_withDensity_eq_integral_smul (gaussianShape_continuous c).measurable]
  have h1 (x : E) : ρ x*fderiv ℝ φ x (V x)=∑ i, a i x*dir φ (b i) x := by
    unfold a dir
    simp_rw [mul_assoc]
    rw [←Finset.mul_sum]
    congr 1
    nth_rw 1 [← b.sum_repr' (V x)]
    rw [map_sum]
    simp_rw [map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm]
  change (∫ x, ρ x*fderiv ℝ φ x (V x)) = ∫ x, ρ x*(φ x*K.sourcePolynomial b x)
  simp_rw [h1]
  rw [integral_finset_sum]
  swap
  · intro i _
    exact ((ha i).continuous.mul (smooth_direction φ hφ (b i)).1.continuous).integrable_of_hasCompactSupport
      (smooth_direction φ hφ (b i)).2.mul_left
  simp_rw [dir_integral_by_parts_C1 volume (a _) φ (ha _) hφ]
  rw [Finset.sum_neg_distrib,←integral_finset_sum]
  swap
  · intro i _
    exact ((dir_continuous_of_C1 (ha i) (b i)).mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.mul_left
  rw [←integral_neg]
  congr 1
  funext x
  rw [←Finset.sum_mul]
  change -((∑ i, dir (fun y=>(gaussianShape c y:ℝ)*inner ℝ (K.hermiteField (K.traceIn b) y) (b i)) (b i) x)*φ x) = _
  rw [K.hermite_source_pointwise b c x]
  change -((-(ρ x)*K.sourcePolynomial b x)*φ x) = _
  ring

#print axioms CubicTensor.hermite_actual_distributional_source
end WassersteinHermite
