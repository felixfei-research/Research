import ChasmanSmoothBallSegment

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 3500000

private theorem continuous_integrable_on_radiusBall {d:ℕ} {R:ℝ}
    {f:(Fin d→ℝ)→ℝ} (hf:Continuous f):
    IntegrableOn f (actualRadiusBall d R) volume:=
  (hf.continuousOn.integrableOn_compact (actual_radiusBall_bounded d R).isCompact_closure).mono_set subset_closure

private theorem pair_integral_variance {d:ℕ} {R:ℝ} (F:(Fin d→ℝ)→ℝ) (hF:Continuous F):
    let μ:=volume.restrict (actualRadiusBall d R)
    let V:ℝ:=μ.real univ
    (∫ z:(Fin d→ℝ)×(Fin d→ℝ),(F z.1-F z.2)^2 ∂μ.prod μ)=
      2*V*(∫ x,F x^2 ∂μ)-2*(∫ x,F x ∂μ)^2:=by
  let μ:Measure (Fin d→ℝ):=volume.restrict (actualRadiusBall d R)
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact (actual_radiusBall_measure_finite _ _).lt_top⟩
  have hi:Integrable F μ:=continuous_integrable_on_radiusBall hF
  have hs:Integrable (fun x=>(F x)^2) μ:=continuous_integrable_on_radiusBall (hF.pow 2)
  intro μ' V
  change (∫ z:(Fin d→ℝ)×(Fin d→ℝ),(F z.1-F z.2)^2 ∂μ.prod μ)=
      2*(μ.real univ)*(∫ x,F x^2 ∂μ)-2*(∫ x,F x ∂μ)^2
  have h1:Integrable (fun z:(Fin d→ℝ)×(Fin d→ℝ)=>F z.1^2) (μ.prod μ):=hs.comp_fst μ
  have h2:Integrable (fun z:(Fin d→ℝ)×(Fin d→ℝ)=>F z.1*F z.2) (μ.prod μ):=hi.mul_prod hi
  have h3:Integrable (fun z:(Fin d→ℝ)×(Fin d→ℝ)=>F z.2^2) (μ.prod μ):=hs.comp_snd μ
  have E:(fun z:(Fin d→ℝ)×(Fin d→ℝ)=>(F z.1-F z.2)^2)=
      (fun z=>F z.1^2-2*(F z.1*F z.2)+F z.2^2):=by funext z;ring
  rw [E]
  change (∫ z,((fun z:(Fin d→ℝ)×(Fin d→ℝ)=>F z.1^2)-(fun z:(Fin d→ℝ)×(Fin d→ℝ)=>2*(F z.1*F z.2))) z+
    (fun z:(Fin d→ℝ)×(Fin d→ℝ)=>F z.2^2) z ∂μ.prod μ)=_
  rw [integral_add (h1.sub (h2.const_mul 2)) h3]
  simp only [Pi.sub_apply]
  rw [integral_sub h1 (h2.const_mul 2),integral_const_mul,integral_prod_mul,integral_fun_fst (fun x=>F x^2),integral_fun_snd (fun x=>F x^2)]
  simp [smul_eq_mul]
  ring

private lemma half_segment_integrable_product {d:ℕ} {R:ℝ} (g:(Fin d→ℝ)→ℝ) (hg:Continuous g):
    Integrable (fun z:((Fin d→ℝ)×(Fin d→ℝ))×ℝ=>g (plateSegment z.1.1 z.1.2 z.2))
      (((volume.restrict (actualRadiusBall d R)).prod (volume.restrict (actualRadiusBall d R))).prod
        (volume.restrict (Ioc (0:ℝ) (1/2)))):=by
  have hc:Continuous (fun z:((Fin d→ℝ)×(Fin d→ℝ))×ℝ=>g (plateSegment z.1.1 z.1.2 z.2)):=by
    apply hg.comp
    unfold plateSegment
    fun_prop
  rw [Measure.prod_restrict,Measure.prod_restrict]
  have hK: IsCompact (closure (actualRadiusBall d R)):=(actual_radiusBall_bounded d R).isCompact_closure
  exact (hc.continuousOn.integrableOn_compact ((hK.prod hK).prod isCompact_Icc)).mono_set
    (prod_mono (prod_mono subset_closure subset_closure) Ioc_subset_Icc_self)

private lemma pair_members_ae {d:ℕ} {R:ℝ}:
    ∀ᵐ z:(Fin d→ℝ)×(Fin d→ℝ) ∂((volume.restrict (actualRadiusBall d R)).prod (volume.restrict (actualRadiusBall d R))),
      z.1∈actualRadiusBall d R ∧ z.2∈actualRadiusBall d R:=by
  rw [Measure.prod_restrict]
  exact ae_restrict_mem ((actual_radiusBall_measurable d R).prod (actual_radiusBall_measurable d R))

/-- Integrating the first half segment over both endpoints has an
explicit upper bound by the actual gradient mass times ball volume. -/
theorem half_segment_product_bound {d:ℕ} {R:ℝ} (hR:0<R)
    (g:(Fin d→ℝ)→ℝ) (hg:Continuous g) (hgn:∀x,0≤g x):
    let μ:=volume.restrict (actualRadiusBall d R)
    (∫ z:(Fin d→ℝ)×(Fin d→ℝ),(∫ t in Ioc (0:ℝ) (1/2),g (plateSegment z.1 z.2 t)) ∂μ.prod μ)≤
      (1/2)*(2:ℝ)^d*(μ.real univ)*(∫ x,g x ∂μ):=by
  let μ:Measure (Fin d→ℝ):=volume.restrict (actualRadiusBall d R)
  let ν:Measure ℝ:=volume.restrict (Ioc (0:ℝ) (1/2))
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact (actual_radiusBall_measure_finite _ _).lt_top⟩
  letI:IsFiniteMeasure ν:=⟨by dsimp [ν];rw [Measure.restrict_apply_univ,Real.volume_Ioc];finiteness⟩
  intro μ'
  change (∫ z:(Fin d→ℝ)×(Fin d→ℝ),∫ t,g (plateSegment z.1 z.2 t) ∂ν ∂μ.prod μ)≤
    (1/2)*(2:ℝ)^d*(μ.real univ)*(∫ x,g x ∂μ)
  have hH:=half_segment_integrable_product (R:=R) g hg
  change Integrable (fun z:((Fin d→ℝ)×(Fin d→ℝ))×ℝ=>g (plateSegment z.1.1 z.1.2 z.2)) ((μ.prod μ).prod ν) at hH
  rw [integral_integral_swap hH]
  have hIn:∀ᵐ t∂ν,(∫ z:(Fin d→ℝ)×(Fin d→ℝ),g (plateSegment z.1 z.2 t) ∂μ.prod μ)≤
      (2:ℝ)^d*(μ.real univ)*(∫ x,g x ∂μ):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,hH.prod_left_ae] with t ht hIt
    change t∈Ioc (0:ℝ) (1/2) at ht
    change Integrable (fun z:(Fin d→ℝ)×(Fin d→ℝ)=>g (plateSegment z.1 z.2 t)) (μ.prod μ) at hIt
    rw [integral_prod_symm _ hIt]
    have hUpper:∀ᵐ y∂μ,(∫ x,g (plateSegment x y t) ∂μ)≤(2:ℝ)^d*(∫ x,g x ∂μ):=by
      filter_upwards [ae_restrict_mem (actual_radiusBall_measurable d R)] with y hy
      exact actual_ball_contraction_integral hR ht.1.le ht.2 hy g hg hgn
    have H:=integral_mono_ae hIt.integral_prod_right (integrable_const ((2:ℝ)^d*(∫ x,g x ∂μ))) hUpper
    rw [integral_const,smul_eq_mul] at H
    exact H.trans_eq (by ring)
  have H:=integral_mono_ae hH.integral_prod_right
    (integrable_const ((2:ℝ)^d*(μ.real univ)*(∫ x,g x ∂μ))) hIn
  rw [integral_const,smul_eq_mul] at H
  have hvol:ν.real univ=1/2:=by
    dsimp [ν];rw [measureReal_restrict_apply_univ,Measure.real_def,Real.volume_Ioc];norm_num
  rw [hvol] at H
  exact H.trans_eq (by ring)

/-- Genuine smooth-function Poincaré variance estimate on each ball of
radius 0<R≤1, with controlled dimension constant from integrated
straight segments, not an assumed Poincaré theorem. -/
theorem smooth_ball_variance_poincare {d:ℕ} {R:ℝ} (hR:0<R) (hR1:R≤1)
    (F:(Fin d→ℝ)→ℝ) (hF:ContDiff ℝ 1 F):
    let μ:=volume.restrict (actualRadiusBall d R)
    let V:=μ.real univ
    V*(∫ x,F x^2 ∂μ)-(∫ x,F x ∂μ)^2≤
      2*(2:ℝ)^d*V*(∫ x,plateGradientEnergy F x ∂μ):=by
  let μ:Measure (Fin d→ℝ):=volume.restrict (actualRadiusBall d R)
  let ν:Measure ℝ:=volume.restrict (Ioc (0:ℝ) (1/2))
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact (actual_radiusBall_measure_finite _ _).lt_top⟩
  letI:IsFiniteMeasure ν:=⟨by dsimp [ν];rw [Measure.restrict_apply_univ,Real.volume_Ioc];finiteness⟩
  let g:=plateGradientEnergy F
  have hg:Continuous g:=plateGradientEnergy_continuous hF
  have hgn:∀x,0≤g x:=plateGradientEnergy_nonneg F
  intro μ' V
  change μ.real univ*(∫ x,F x^2 ∂μ)-(∫ x,F x ∂μ)^2≤
    2*(2:ℝ)^d*μ.real univ*(∫ x,g x ∂μ)
  have hH:=half_segment_integrable_product (R:=R) g hg
  change Integrable (fun z:((Fin d→ℝ)×(Fin d→ℝ))×ℝ=>g (plateSegment z.1.1 z.1.2 z.2)) ((μ.prod μ).prod ν) at hH
  let A:(Fin d→ℝ)×(Fin d→ℝ)→ℝ:=fun z=>∫ t,g (plateSegment z.1 z.2 t) ∂ν
  have hA:Integrable A (μ.prod μ):=hH.integral_prod_left
  have hAs:Integrable (fun z=>A (Prod.swap z)) (μ.prod μ):=hA.swap
  have hD:Integrable (fun z:(Fin d→ℝ)×(Fin d→ℝ)=>(F z.1-F z.2)^2) (μ.prod μ):=by
    dsimp [μ]
    rw [Measure.prod_restrict]
    have hK: IsCompact (closure (actualRadiusBall d R)):=(actual_radiusBall_bounded d R).isCompact_closure
    have H:Continuous (fun z:(Fin d→ℝ)×(Fin d→ℝ)=>(F z.1-F z.2)^2):=((hF.continuous.comp continuous_fst).sub
      (hF.continuous.comp continuous_snd)).pow 2
    exact (H.continuousOn.integrableOn_compact (hK.prod hK)).mono_set (prod_mono subset_closure subset_closure)
  have hI:∀ᵐ z∂μ.prod μ,(F z.1-F z.2)^2≤4*A z+4*A (Prod.swap z):=by
    filter_upwards [pair_members_ae (d:=d) (R:=R)] with z hz
    exact smooth_pair_segment_bound hF hR hR1 hz.1 hz.2
  have H:=integral_mono_ae hD ((hA.const_mul 4).add (hAs.const_mul 4)) hI
  simp only [Pi.add_apply] at H
  rw [integral_add (hA.const_mul 4) (hAs.const_mul 4),integral_const_mul,integral_const_mul,
    integral_prod_swap A] at H
  have hHalf:=half_segment_product_bound (d:=d) hR g hg hgn
  change (∫ z,A z ∂μ.prod μ)≤(1/2)*(2:ℝ)^d*(μ.real univ)*(∫ x,g x ∂μ) at hHalf
  have HV:=pair_integral_variance (R:=R) F hF.continuous
  change (∫ z:(Fin d→ℝ)×(Fin d→ℝ),(F z.1-F z.2)^2 ∂μ.prod μ)=
    2*μ.real univ*(∫ x,F x^2 ∂μ)-2*(∫ x,F x ∂μ)^2 at HV
  rw [HV] at H
  linarith only [H,hHalf]

#print axioms smooth_ball_variance_poincare
end
end ChasmanFreePlate
