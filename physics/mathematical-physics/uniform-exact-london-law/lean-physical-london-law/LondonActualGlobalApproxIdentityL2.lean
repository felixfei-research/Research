import LondonActualGlobalL2Translation
import LondonActualGlobalWeakConvolution
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace Convolution
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][MeasurableSpace X][BorelSpace X][FiniteDimensional ℝ X]
variable (ν:Measure X)[IsAddHaarMeasure ν]

lemma london_l2_reflect_translate_mem {f:X→ℝ}(hf:MemLp f 2 ν)(x:X):
    MemLp (fun y=>f (x-y)) 2 ν:=
  hf.comp_measurePreserving (measurePreserving_sub_left ν x)

lemma london_mollifier_weighted_sq (φ f:X→ℝ)(hφ:Continuous φ)(hφS:HasCompactSupport φ)
    (hPos:∀y,0≤φ y)(hf:MemLp f 2 ν):
    MemLp (fun y=>Real.sqrt (φ y)*f y) 2 ν:=by
  have hC:Continuous (fun y=>Real.sqrt (φ y)):=Real.continuous_sqrt.comp hφ
  have hS:HasCompactSupport (fun y=>Real.sqrt (φ y)):=hφS.comp_left (g:=Real.sqrt) (by simp)
  obtain ⟨C,hC0⟩:=hS.exists_bound_of_continuous hC
  refine (hf.norm.const_mul C).mono' (hC.aestronglyMeasurable.mul hf.1) ?_
  exact Eventually.of_forall (fun y=>by rw [norm_mul];exact mul_le_mul_of_nonneg_right (hC0 y) (norm_nonneg _))

/-- Jensen for the actual normalized compact convolution kernel,
on an arbitrary L² input. -/
lemma london_mollifier_jensen (f φ:X→ℝ)(hf:MemLp f 2 ν)
    (hφ:Continuous φ)(hφS:HasCompactSupport φ)(hPos:∀y,0≤φ y)(hMass:(∫y,φ y ∂ν)=1)(x:X):
    (londonScalarConvolution ν f φ x-f x)^2≤∫y,φ y*(f (x-y)-f x)^2 ∂ν:=by
  let g:=fun y:X=>Real.sqrt (φ y)
  let F:=fun y:X=>f (x-y)-f x
  have hg:MemLp g 2 ν:=
    (Real.continuous_sqrt.comp hφ).memLp_of_hasCompactSupport (hφS.comp_left (g:=Real.sqrt) (by simp))
  have hft:=london_l2_reflect_translate_mem ν hf x
  have hA:=london_mollifier_weighted_sq ν φ (fun y=>f (x-y)) hφ hφS hPos hft
  have hB:=hg.const_mul (f x)
  have hV:MemLp (fun y=>g y*F y) 2 ν:=by
    convert hA.sub hB using 1
    funext y;change Real.sqrt (φ y)*(f (x-y)-f x)=Real.sqrt (φ y)*f (x-y)-f x*Real.sqrt (φ y)
    ring
  have hCS:=actual_london_integral_square_CS ν g (fun y=>g y*F y) hg hV
  have hAeq:(∫y:X,g y*(g y*F y) ∂ν)=londonScalarConvolution ν f φ x-f x:=by
    have H:(fun y:X=>g y*(g y*F y))=(fun y:X=>φ y*f (x-y)-φ y*f x):=by
      funext y
      change Real.sqrt (φ y)*(Real.sqrt (φ y)*(f (x-y)-f x))=_
      rw [←mul_assoc,←pow_two,Real.sq_sqrt (hPos y)]
      ring
    rw [H,integral_sub,integral_mul_const,hMass,one_mul,london_scalar_convolution_swap]
    · have hφl:MemLp φ 2 ν:=hφ.memLp_of_hasCompactSupport hφS
      exact hft.integrable_mul hφl |>.congr (Eventually.of_forall (fun y=>by change f (x-y)*φ y=φ y*f (x-y);ring))
    · exact (hφ.integrable_of_hasCompactSupport hφS).mul_const _
  have hgSq:∀y:X,(g y)^2=φ y:=fun y=>Real.sq_sqrt (hPos y)
  have hVeq:∀y:X,(g y*F y)^2=φ y*(F y)^2:=by intro y;rw [mul_pow,hgSq]
  rw [hAeq] at hCS
  simp_rw [hgSq,hVeq] at hCS
  rw [hMass,one_mul] at hCS
  exact hCS

/-- Every full L² input is strongly approximated by every sufficiently
narrow normalized nonnegative compact C1 mollifier. The proof uses
literal translation continuity and the positive product integral,
so no smoothness or support of the input is imposed. -/
theorem actual_london_global_L2_approximate_identity [ν.Regular](f:X→ℝ)(hf:MemLp f 2 ν)
    (hfm:Measurable f){ε:ℝ}(he:0<ε):
    ∃δ:ℝ,0<δ ∧ ∀φ:X→ℝ,ContDiff ℝ 1 φ→HasCompactSupport φ→
      (∀y,0≤φ y)→(∫y,φ y ∂ν)=1→(∀y,δ≤‖y‖→φ y=0)→
      MemLp (londonScalarConvolution ν f φ) 2 ν ∧
      (∫x,(londonScalarConvolution ν f φ x-f x)^2 ∂ν)≤ε:=by
  obtain ⟨δ,hd,hNear⟩:=actual_london_L2_translation_small ν f hf he
  refine ⟨δ,hd,?_⟩
  intro φ hφ hφS hPos hMass hSupp
  let H:=fun x y:X=>φ y*(f (x-y)-f x)^2
  let g:=londonScalarConvolution ν f φ
  have hH:Measurable (Function.uncurry H):=by
    unfold H Function.uncurry
    exact (hφ.continuous.measurable.comp measurable_snd).mul
      (((hfm.comp (measurable_fst.sub measurable_snd)).sub (hfm.comp measurable_fst)).pow_const _)
  have hP:∀x y,0≤H x y:=fun x y=>mul_nonneg (hPos y) (sq_nonneg _)
  have hY:∀y:X,Integrable (fun x=>H x y) ν:=by
    intro y;exact ((london_l2_translate_mem ν hf y).sub hf).integrable_sq.const_mul _
  have hYBound:∀y:X,(∫x,H x y ∂ν)≤ε*φ y:=by
    intro y
    unfold H
    rw [integral_const_mul,mul_comm ε]
    by_cases h:‖y‖<δ
    · exact mul_le_mul_of_nonneg_left (hNear y h) (hPos y)
    · simp [hSupp y (le_of_not_gt h)]
  have hOuter:Integrable (fun y=>∫x,‖H x y‖ ∂ν) ν:=by
    have hMeas:StronglyMeasurable (fun y=>∫x,H x y ∂ν):=
      hH.stronglyMeasurable.integral_prod_left
    have heq:(fun y=>∫x,‖H x y‖ ∂ν)=(fun y=>∫x,H x y ∂ν):=by funext y;apply integral_congr_ae;exact Eventually.of_forall (fun x=>Real.norm_of_nonneg (hP x y))
    rw [heq]
    apply (hφ.continuous.integrable_of_hasCompactSupport hφS |>.const_mul ε).mono' hMeas.aestronglyMeasurable
    exact Eventually.of_forall (fun y=>by rw [Real.norm_of_nonneg (integral_nonneg (fun x=>hP x y))];exact hYBound y)
  have hHint:Integrable (Function.uncurry H) (ν.prod ν):=
    (integrable_prod_iff' hH.aestronglyMeasurable).2 ⟨Eventually.of_forall hY,hOuter⟩
  have hBound:Integrable (fun x=>∫y,H x y ∂ν) ν:=hHint.integral_prod_left
  have hJ:∀x:X,(g x-f x)^2≤∫y,H x y ∂ν:=
    london_mollifier_jensen ν f φ hf hφ.continuous hφS hPos hMass
  have hg:Continuous g:=(hφS.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (hf.locallyIntegrable (by norm_num)) hφ).continuous
  have hDiffInt:Integrable (fun x:X=>(g x-f x)^2) ν:=by
    apply hBound.mono' ((hg.measurable.sub hfm).pow_const _).aestronglyMeasurable
    exact Eventually.of_forall (fun x=>by rw [Real.norm_of_nonneg (sq_nonneg _)];exact hJ x)
  have hDiff:MemLp (fun x:X=>g x-f x) 2 ν:=(memLp_two_iff_integrable_sq
    ((hg.measurable.sub hfm).aestronglyMeasurable)).2 hDiffInt
  refine ⟨?_,?_⟩
  · convert hDiff.add hf using 1
    funext x;change g x=(g x-f x)+f x;ring
  · calc
      _≤∫x,∫y,H x y ∂ν ∂ν:=integral_mono hDiffInt hBound hJ
      _=∫y,∫x,H x y ∂ν ∂ν:=integral_integral_swap hHint
      _≤∫y,ε*φ y ∂ν:=by
        apply integral_mono_of_nonneg (Eventually.of_forall (fun y=>integral_nonneg (fun x=>hP x y)))
           (hφ.continuous.integrable_of_hasCompactSupport hφS |>.const_mul ε) (Eventually.of_forall hYBound)
      _=ε:=by rw [integral_const_mul,hMass,mul_one]

#print axioms actual_london_global_L2_approximate_identity
end
end LondonLower
