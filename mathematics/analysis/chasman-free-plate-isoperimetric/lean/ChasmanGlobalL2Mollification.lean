import ChasmanSmoothBallVariance
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space

/- Generic Haar convolution and L² approximation lemmas adapted from
   the author's existing London actual-L² proof modules
   (LocalConvolution, GlobalWeakConvolution, GlobalL2Translation,
   GlobalApproxIdentityL2). No London mathematical hypotheses or
   project binaries are imported. -/
namespace ChasmanFreePlate
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace Convolution
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
/-- Genuine scalar L² Cauchy–Schwarz directly on the actual integral. -/
theorem actual_plate_integral_square_CS {α:Type*} [MeasurableSpace α]
    (μ:Measure α) (f g:α→ℝ) (hf:MemLp f 2 μ)(hg:MemLp g 2 μ):
    (∫x,f x*g x ∂μ)^2 ≤ (∫x,(f x)^2 ∂μ)*(∫x,(g x)^2 ∂μ) := by
  let F := hf.toLp f
  let G := hg.toLp g
  have hfg : ⟪F,G⟫_ℝ = ∫x,f x*g x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
    change inner ℝ (hf.toLp f x) (hg.toLp g x) = _
    rw [hx,hy]
    simp [mul_comm]
  have hff : ⟪F,F⟫_ℝ = ∫x,(f x)^2 ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    change inner ℝ (hf.toLp f x) (hf.toLp f x) = _
    rw [hx]
    simp [pow_two]
  have hgg : ⟪G,G⟫_ℝ = ∫x,(g x)^2 ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    change inner ℝ (hg.toLp g x) (hg.toLp g x) = _
    rw [hx]
    simp [pow_two]
  simpa [hfg,hff,hgg,pow_two] using real_inner_mul_inner_self_le F G

variable {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][MeasurableSpace X][BorelSpace X][FiniteDimensional ℝ X]
variable (ν:Measure X)[IsAddHaarMeasure ν]

def plateScalarConvolution (f φ:X→ℝ):X→ℝ:=
  f ⋆[ContinuousLinearMap.mul ℝ ℝ,ν] φ

lemma plate_scalar_convolution_swap (f φ:X→ℝ)(x:X):
    plateScalarConvolution ν f φ x=∫y,φ y*f (x-y) ∂ν:=by
  unfold plateScalarConvolution
  rw [convolution_eq_swap (ContinuousLinearMap.mul ℝ ℝ)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change f (x-y)*φ y=φ y*f (x-y)
  ring

lemma plate_l2_translate_mem {f:X→ℝ}(hf:MemLp f 2 ν)(a:X):
    MemLp (fun x=>f (x-a)) 2 ν:=
  hf.comp_measurePreserving (measurePreserving_sub_right ν a)

/-- Strong continuity of literal translations in L², on the full
Haar space, including arbitrary measurable square-integrable inputs. -/
theorem actual_plate_L2_translation_small [ν.Regular](f:X→ℝ)(hf:MemLp f 2 ν)
    {ε:ℝ}(he:0<ε):
    ∃δ:ℝ,0<δ ∧ ∀a:X,‖a‖<δ→(∫x,(f (x-a)-f x)^2 ∂ν)≤ε:=by
  have hF:MemLp f (ENNReal.ofReal (2:ℝ)) ν:=by simpa using hf
  obtain ⟨g,hgS,hErr,hg,hgL⟩:=hF.exists_hasCompactSupport_integral_rpow_sub_le
    (by norm_num:0<(2:ℝ)) (show 0<ε/12 by positivity)
  have hg2:MemLp g 2 ν:=by simpa using hgL
  have hErr':(∫x,(f x-g x)^2 ∂ν)≤ε/12:=by
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs] using hErr
  obtain ⟨R,hR⟩:=hgS.isCompact.isBounded.subset_closedBall (0:X)
  let B:=max 1 R+2
  let K:=closedBall (0:X) B
  let C:=ν.real K
  have hC:0≤C:=measureReal_nonneg
  let η:=Real.sqrt (ε/(12*(C+1)))
  have hη:0<η:=Real.sqrt_pos.2 (by positivity)
  obtain ⟨d,hd,hNear⟩:=Metric.uniformContinuous_iff.mp (hgS.uniformContinuous_of_continuous hg) η hη
  let δ:=min d 1
  refine ⟨δ,lt_min hd zero_lt_one,?_⟩
  intro a ha
  have hD:∀x:X,|g (x-a)-g x|≤η:=by
    intro x
    have h:dist (x-a) x<d:=by simpa [dist_eq_norm] using ha.trans_le (min_le_left d 1)
    simpa [Real.dist_eq] using (hNear h).le
  have hOut:∀x:X,x∉K→g (x-a)=0∧g x=0:=by
    intro x hx
    have hN:B<‖x‖:=by simpa [K,mem_closedBall,dist_zero_right] using hx
    have ha1:‖a‖<1:=ha.trans_le (min_le_right d 1)
    have hT:=norm_sub_le x a
    have hT':‖x‖≤‖x-a‖+‖a‖:=by simpa only [sub_add_cancel] using norm_add_le (x-a) a
    have hG:∀z:X,R<‖z‖→g z=0:=by
      intro z hz
      by_contra h
      have H:=hR (subset_tsupport g (Function.mem_support.mpr h))
      rw [mem_closedBall,dist_zero_right] at H
      linarith only [hz,H]
    have hBR:R+2≤B:=by unfold B;linarith [le_max_right (1:ℝ) R]
    exact ⟨hG _ (by linarith only [hN,ha1,hT',hBR]),hG _ (by linarith only [hN,hBR])⟩
  have hI:Integrable (fun x:X=>(g (x-a)-g x)^2) ν:=((plate_l2_translate_mem ν hg2 a).sub hg2).integrable_sq
  have hBd:Integrable (K.indicator (fun _ :X=>η^2)) ν:=
    (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const measure_closedBall_lt_top.ne (by finiteness))
  have hGerr:(∫x,(g (x-a)-g x)^2 ∂ν)≤ε/12:=by
    calc
      _≤∫x,K.indicator (fun _ :X=>η^2) x ∂ν:=by
        apply integral_mono hI hBd
        intro x
        change (g (x-a)-g x)^2≤K.indicator (fun _ :X=>η^2) x
        by_cases hx:x∈K
        · rw [indicator_of_mem hx]
          exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (hD x) 2)
        · rw [indicator_of_notMem hx,(hOut x hx).1,(hOut x hx).2];norm_num
      _=C*η^2:=by rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul]
      _≤ε/12:=by
        rw [Real.sq_sqrt (by positivity:0≤ε/(12*(C+1)))]
        rw [←mul_div_assoc,div_le_iff₀ (by positivity:0<12*(C+1))]
        nlinarith only [he]
  let A:=fun x:X=>(f (x-a)-g (x-a))^2
  let D:=fun x:X=>(g (x-a)-g x)^2
  let F:=fun x:X=>(f x-g x)^2
  have hA:Integrable A ν:=((plate_l2_translate_mem ν hf a).sub (plate_l2_translate_mem ν hg2 a)).integrable_sq
  have hBint:Integrable (fun x:X=>3*(A x+D x+F x)) ν:=((hA.add hI).add (hf.sub hg2).integrable_sq).const_mul 3
  have H:(∫x,(f (x-a)-f x)^2 ∂ν)≤∫x,3*(A x+D x+F x) ∂ν:=by
    apply integral_mono ((plate_l2_translate_mem ν hf a).sub hf).integrable_sq hBint
    intro x
    change (f (x-a)-f x)^2≤3*(A x+D x+F x)
    unfold A D F
    nlinarith [sq_nonneg ((f (x-a)-g (x-a))-(g (x-a)-g x)),
      sq_nonneg ((f (x-a)-g (x-a))+(f x-g x)),sq_nonneg ((g (x-a)-g x)+(f x-g x))]
  have hDint:Integrable D ν:=hI
  have hFint:Integrable F ν:=(hf.sub hg2).integrable_sq
  have hAD : Integrable (fun x=>A x+D x) ν:=hA.add hDint
  rw [integral_const_mul,integral_add hAD hFint,integral_add hA hDint] at H
  have hAeq:(∫x,A x ∂ν)=∫x,F x ∂ν:=integral_sub_right_eq_self F a
  rw [hAeq] at H
  exact H.trans (by linarith only [hErr',hGerr,he])

lemma plate_l2_reflect_translate_mem {f:X→ℝ}(hf:MemLp f 2 ν)(x:X):
    MemLp (fun y=>f (x-y)) 2 ν:=
  hf.comp_measurePreserving (measurePreserving_sub_left ν x)

lemma plate_mollifier_weighted_sq (φ f:X→ℝ)(hφ:Continuous φ)(hφS:HasCompactSupport φ)
    (hPos:∀y,0≤φ y)(hf:MemLp f 2 ν):
    MemLp (fun y=>Real.sqrt (φ y)*f y) 2 ν:=by
  have hC:Continuous (fun y=>Real.sqrt (φ y)):=Real.continuous_sqrt.comp hφ
  have hS:HasCompactSupport (fun y=>Real.sqrt (φ y)):=hφS.comp_left (g:=Real.sqrt) (by simp)
  obtain ⟨C,hC0⟩:=hS.exists_bound_of_continuous hC
  refine (hf.norm.const_mul C).mono' (hC.aestronglyMeasurable.mul hf.1) ?_
  exact Eventually.of_forall (fun y=>by rw [norm_mul];exact mul_le_mul_of_nonneg_right (hC0 y) (norm_nonneg _))

/-- Jensen for the actual normalized compact convolution kernel,
on an arbitrary L² input. -/
lemma plate_mollifier_jensen (f φ:X→ℝ)(hf:MemLp f 2 ν)
    (hφ:Continuous φ)(hφS:HasCompactSupport φ)(hPos:∀y,0≤φ y)(hMass:(∫y,φ y ∂ν)=1)(x:X):
    (plateScalarConvolution ν f φ x-f x)^2≤∫y,φ y*(f (x-y)-f x)^2 ∂ν:=by
  let g:=fun y:X=>Real.sqrt (φ y)
  let F:=fun y:X=>f (x-y)-f x
  have hg:MemLp g 2 ν:=
    (Real.continuous_sqrt.comp hφ).memLp_of_hasCompactSupport (hφS.comp_left (g:=Real.sqrt) (by simp))
  have hft:=plate_l2_reflect_translate_mem ν hf x
  have hA:=plate_mollifier_weighted_sq ν φ (fun y=>f (x-y)) hφ hφS hPos hft
  have hB:=hg.const_mul (f x)
  have hV:MemLp (fun y=>g y*F y) 2 ν:=by
    convert hA.sub hB using 1
    funext y;change Real.sqrt (φ y)*(f (x-y)-f x)=Real.sqrt (φ y)*f (x-y)-f x*Real.sqrt (φ y)
    ring
  have hCS:=actual_plate_integral_square_CS ν g (fun y=>g y*F y) hg hV
  have hAeq:(∫y:X,g y*(g y*F y) ∂ν)=plateScalarConvolution ν f φ x-f x:=by
    have H:(fun y:X=>g y*(g y*F y))=(fun y:X=>φ y*f (x-y)-φ y*f x):=by
      funext y
      change Real.sqrt (φ y)*(Real.sqrt (φ y)*(f (x-y)-f x))=_
      rw [←mul_assoc,←pow_two,Real.sq_sqrt (hPos y)]
      ring
    rw [H,integral_sub,integral_mul_const,hMass,one_mul,plate_scalar_convolution_swap]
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
theorem actual_plate_global_L2_approximate_identity [ν.Regular](f:X→ℝ)(hf:MemLp f 2 ν)
    (hfm:Measurable f){ε:ℝ}(he:0<ε):
    ∃δ:ℝ,0<δ ∧ ∀φ:X→ℝ,ContDiff ℝ 1 φ→HasCompactSupport φ→
      (∀y,0≤φ y)→(∫y,φ y ∂ν)=1→(∀y,δ≤‖y‖→φ y=0)→
      MemLp (plateScalarConvolution ν f φ) 2 ν ∧
      (∫x,(plateScalarConvolution ν f φ x-f x)^2 ∂ν)≤ε:=by
  obtain ⟨δ,hd,hNear⟩:=actual_plate_L2_translation_small ν f hf he
  refine ⟨δ,hd,?_⟩
  intro φ hφ hφS hPos hMass hSupp
  let H:=fun x y:X=>φ y*(f (x-y)-f x)^2
  let g:=plateScalarConvolution ν f φ
  have hH:Measurable (Function.uncurry H):=by
    unfold H Function.uncurry
    exact (hφ.continuous.measurable.comp measurable_snd).mul
      (((hfm.comp (measurable_fst.sub measurable_snd)).sub (hfm.comp measurable_fst)).pow_const _)
  have hP:∀x y,0≤H x y:=fun x y=>mul_nonneg (hPos y) (sq_nonneg _)
  have hY:∀y:X,Integrable (fun x=>H x y) ν:=by
    intro y;exact ((plate_l2_translate_mem ν hf y).sub hf).integrable_sq.const_mul _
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
    plate_mollifier_jensen ν f φ hf hφ.continuous hφS hPos hMass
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


#print axioms actual_plate_global_L2_approximate_identity
end
end ChasmanFreePlate
