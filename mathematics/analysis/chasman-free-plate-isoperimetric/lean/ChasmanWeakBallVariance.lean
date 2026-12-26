import ChasmanWeakBallApproximation

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 6000000

private theorem plate_pair_sq_integrable {X:Type*}[MeasurableSpace X]
    {μ:Measure X}[IsFiniteMeasure μ] {F:X→ℝ}(hF:MemLp F 2 μ):
    Integrable (fun z:X×X=>(F z.1-F z.2)^2) (μ.prod μ) := by
  have hi:Integrable F μ:=hF.integrable (by norm_num)
  have hs:Integrable (fun x=>F x^2) μ:=hF.integrable_sq
  have h1:Integrable (fun z:X×X=>F z.1^2) (μ.prod μ):=hs.comp_fst μ
  have h2:Integrable (fun z:X×X=>F z.1*F z.2) (μ.prod μ):=hi.mul_prod hi
  have h3:Integrable (fun z:X×X=>F z.2^2) (μ.prod μ):=hs.comp_snd μ
  have E:(fun z:X×X=>(F z.1-F z.2)^2)=
      (fun z=>F z.1^2-2*(F z.1*F z.2)+F z.2^2):=by funext z;ring
  rw [E]
  exact (h1.sub (h2.const_mul 2)).add h3

/-- Actual finite-measure variance identity, now for arbitrary L²
functions, not only continuous test functions. -/
theorem plate_pair_integral_variance {X:Type*}[MeasurableSpace X]
    {μ:Measure X}[IsFiniteMeasure μ] (F:X→ℝ)(hF:MemLp F 2 μ):
    (∫ z:X×X,(F z.1-F z.2)^2 ∂μ.prod μ)=
      2*(μ.real univ)*(∫ x,F x^2 ∂μ)-2*(∫ x,F x ∂μ)^2 := by
  have hi:Integrable F μ:=hF.integrable (by norm_num)
  have hs:Integrable (fun x=>F x^2) μ:=hF.integrable_sq
  have h1:Integrable (fun z:X×X=>F z.1^2) (μ.prod μ):=hs.comp_fst μ
  have h2:Integrable (fun z:X×X=>F z.1*F z.2) (μ.prod μ):=hi.mul_prod hi
  have h3:Integrable (fun z:X×X=>F z.2^2) (μ.prod μ):=hs.comp_snd μ
  have E:(fun z:X×X=>(F z.1-F z.2)^2)=
      (fun z=>F z.1^2-2*(F z.1*F z.2)+F z.2^2):=by funext z;ring
  rw [E]
  change (∫ z,((fun z:X×X=>F z.1^2)-(fun z:X×X=>2*(F z.1*F z.2))) z+
    (fun z:X×X=>F z.2^2) z ∂μ.prod μ)=_
  rw [integral_add (h1.sub (h2.const_mul 2)) h3]
  simp only [Pi.sub_apply]
  rw [integral_sub h1 (h2.const_mul 2),integral_const_mul,integral_prod_mul,
    integral_fun_fst (fun x=>F x^2),integral_fun_snd (fun x=>F x^2)]
  simp [smul_eq_mul]
  ring

/-- Elementary quantitative comparison of arbitrary L² variances by
an L² approximant. No compactness passage or derivative assumed. -/
theorem plate_variance_approx_bound {X:Type*}[MeasurableSpace X]
    {μ:Measure X}[IsFiniteMeasure μ] (F f:X→ℝ)(hF:MemLp F 2 μ)(hf:MemLp f 2 μ):
    μ.real univ*(∫x,F x^2 ∂μ)-(∫x,F x ∂μ)^2≤
      2*(μ.real univ*(∫x,f x^2 ∂μ)-(∫x,f x ∂μ)^2)+
      2*μ.real univ*(∫x,(F x-f x)^2 ∂μ) := by
  let A:=F-f
  have hA:MemLp A 2 μ:=hF.sub hf
  have hI:Integrable (fun z:X×X=>(F z.1-F z.2)^2) (μ.prod μ):=plate_pair_sq_integrable hF
  have hIf:Integrable (fun z:X×X=>(f z.1-f z.2)^2) (μ.prod μ):=plate_pair_sq_integrable hf
  have hIa:Integrable (fun z:X×X=>(A z.1-A z.2)^2) (μ.prod μ):=plate_pair_sq_integrable hA
  have H:=integral_mono hI ((hIf.const_mul 2).add (hIa.const_mul 2))
    (fun z=>show (F z.1-F z.2)^2≤2*(f z.1-f z.2)^2+2*(A z.1-A z.2)^2 by
      change (F z.1-F z.2)^2≤2*(f z.1-f z.2)^2+2*((F z.1-f z.1)-(F z.2-f z.2))^2
      nlinarith [sq_nonneg ((f z.1-f z.2)-((F z.1-f z.1)-(F z.2-f z.2)))])
  simp only [Pi.add_apply] at H
  rw [integral_add (hIf.const_mul 2) (hIa.const_mul 2),integral_const_mul,integral_const_mul,
    plate_pair_integral_variance F hF,plate_pair_integral_variance f hf,plate_pair_integral_variance A hA] at H
  change _≤2*(2*(μ.real univ)*(∫x,f x^2 ∂μ)-2*(∫x,f x ∂μ)^2)+
    2*(2*(μ.real univ)*(∫x,(F x-f x)^2 ∂μ)-2*(∫x,A x ∂μ)^2) at H
  linarith [sq_nonneg (∫x,A x ∂μ)]

/-- Variance Poincaré on every strictly inner ball for genuine weak
L² derivatives defined on the unit ball, with an explicit dimension
constant. This theorem has no smoothness or boundary trace assumption
on the input field. -/
theorem plate_weak_ball_inner_variance {d:ℕ}(hd:2≤d)
    {R:ℝ}(hR:0<R)(hR1:R<1)
    (F:(Fin d→ℝ)→ℝ)(G:Fin d→(Fin d→ℝ)→ℝ)
    (hF:MemLp F 2 (volume.restrict (actualOriginBall d)))
    (hG:∀j,MemLp (G j) 2 (volume.restrict (actualOriginBall d)))
    (hW:∀j,PlateWeakPartialOn (actualOriginBall d) j F (G j)):
    let μ:=volume.restrict (actualRadiusBall d R)
    let V:=μ.real univ
    V*(∫x,F x^2 ∂μ)-(∫x,F x ∂μ)^2≤
      8*(2:ℝ)^d*V*(∑j,∫x,(G j x)^2 ∂μ) := by
  let μ:Measure (Fin d→ℝ):=volume.restrict (actualRadiusBall d R)
  let V:ℝ:=μ.real univ
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact (actual_radiusBall_measure_finite _ _).lt_top⟩
  have hV:0≤V:=measureReal_nonneg
  have hm:μ≤volume.restrict (actualOriginBall d):=Measure.restrict_mono (radiusBall_subset_origin hR1.le) le_rfl
  have hFL:MemLp F 2 μ:=hF.mono_measure hm
  have hGL(j:Fin d):MemLp (G j) 2 μ:=(hG j).mono_measure hm
  intro μ' V'
  change V*(∫x,F x^2 ∂μ)-(∫x,F x ∂μ)^2≤8*(2:ℝ)^d*V*(∑j,∫x,(G j x)^2 ∂μ)
  let C:ℝ:=8*(2:ℝ)^d*V*(d:ℝ)+2*V
  have hC:0≤C:=by unfold C;positivity
  apply le_of_forall_pos_le_add
  intro e he
  let ε:=e/(C+1)
  have hε:0<ε:=div_pos he (by positivity)
  obtain ⟨f,hf,hErr,hErrG⟩:=plate_weak_ball_smooth_approximation hd hR hR1 hε F G hF hG hW
  have hfL:MemLp f 2 μ:=plate_memLp_continuous_radiusBall hf.continuous
  have hVapprox:=plate_variance_approx_bound F f hFL hfL
  have hVF: (∫x,(F x-f x)^2 ∂μ)≤ε:=by
    change (∫x,(f x-F x)^2 ∂μ)≤ε at hErr
    have E:(fun x=>(F x-f x)^2)=(fun x=>(f x-F x)^2):=by funext x;ring
    rw [E];exact hErr
  have hsmooth:=smooth_ball_variance_poincare hR hR1.le f hf
  change V*(∫x,f x^2 ∂μ)-(∫x,f x ∂μ)^2≤
      2*(2:ℝ)^d*V*(∫x,plateGradientEnergy f x ∂μ) at hsmooth
  have hPartial(j:Fin d):MemLp (platePartial f j) 2 μ:=
    plate_memLp_continuous_radiusBall ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hGrad(j:Fin d):(∫x,(platePartial f j x)^2 ∂μ)≤
      2*(∫x,(G j x)^2 ∂μ)+2*ε:=by
    have HI:Integrable (fun x=>(platePartial f j x)^2) μ:=(hPartial j).integrable_sq
    have HG:Integrable (fun x=>(G j x)^2) μ:=(hGL j).integrable_sq
    have HE:Integrable (fun x=>(platePartial f j x-G j x)^2) μ:=((hPartial j).sub (hGL j)).integrable_sq
    have H:=integral_mono HI ((HG.const_mul 2).add (HE.const_mul 2))
      (fun x=>show (platePartial f j x)^2≤2*(G j x)^2+2*(platePartial f j x-G j x)^2 by
        nlinarith [sq_nonneg (G j x-(platePartial f j x-G j x))])
    simp only [Pi.add_apply] at H
    rw [integral_add (HG.const_mul 2) (HE.const_mul 2),integral_const_mul,integral_const_mul] at H
    have HE':(∫x,(platePartial f j x-G j x)^2 ∂μ)≤ε:=hErrG j
    linarith only [H,HE']
  have Hsum:(∫x,plateGradientEnergy f x ∂μ)≤
      2*(∑j,∫x,(G j x)^2 ∂μ)+2*(d:ℝ)*ε:=by
    unfold plateGradientEnergy
    rw [integral_finset_sum _ (fun j _=>(hPartial j).integrable_sq)]
    calc
      _≤∑j,(2*(∫x,(G j x)^2 ∂μ)+2*ε):=Finset.sum_le_sum (fun j _=>hGrad j)
      _=_:=by rw [Finset.sum_add_distrib,←Finset.mul_sum];simp;ring
  change V*(∫x,F x^2 ∂μ)-(∫x,F x ∂μ)^2≤
    2*(V*(∫x,f x^2 ∂μ)-(∫x,f x ∂μ)^2)+2*V*(∫x,(F x-f x)^2 ∂μ) at hVapprox
  have HH:=mul_le_mul_of_nonneg_left Hsum (show 0≤2*(2:ℝ)^d*V by positivity)
  have HE:=mul_le_mul_of_nonneg_left hVF (show 0≤2*V by positivity)
  have Hbound:V*(∫x,F x^2 ∂μ)-(∫x,F x ∂μ)^2≤
      8*(2:ℝ)^d*V*(∑j,∫x,(G j x)^2 ∂μ)+C*ε:=by
    unfold C
    linarith only [hVapprox,hsmooth,HH,HE]
  have hCE:C*ε≤e:=by
    unfold ε
    rw [←mul_div_assoc,div_le_iff₀ (by positivity:0<C+1)]
    nlinarith only [he]
  linarith only [Hbound,hCE]

#print axioms plate_weak_ball_inner_variance
end
end ChasmanFreePlate
