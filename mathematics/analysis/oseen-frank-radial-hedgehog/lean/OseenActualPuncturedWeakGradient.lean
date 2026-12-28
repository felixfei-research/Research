import OseenActualDerivativeIntegral
open Real Set Filter MeasureTheory
noncomputable section
namespace OseenRecovery

theorem unitComponentBound (u:Vec3) (hu:vdot u u=1) (i:Fin 3) : |u i|≤1 := by
  unfold vdot at hu
  fin_cases i <;> simp only [Fin.reduceFinMk] <;> apply abs_le.mpr <;> constructor <;>
    nlinarith only [hu,sq_nonneg (u 0),sq_nonneg (u 1),sq_nonneg (u 2)]

theorem ballMeasurable : MeasurableSet euclideanUnitBall := by
  unfold euclideanUnitBall vdot
  exact (isOpen_lt (by fun_prop) continuous_const).measurableSet

set_option maxHeartbeats 800000 in
theorem localWeakGradientAwayOrigin (u:Vec3→Vec3)
    (hlip:∀ y∈euclideanUnitBall,y≠0→LocalLipAt u y)
    (hdiff:∀ᵐ y ∂volume.restrict euclideanUnitBall,DifferentiableAt ℝ u y)
    (hunit:∀ᵐ y ∂volume.restrict euclideanUnitBall,vdot (u y) (u y)=1)
    (humeas:∀ i:Fin 3,Measurable (fun y=>u y i))
    (i j:Fin 3) (φ:Vec3→ℝ) (hφ:ContDiff ℝ 1 φ) (hc:HasCompactSupport φ)
    (hs:tsupport φ⊆euclideanUnitBall \ {0}) :
    (∫ y in euclideanUnitBall,u y i*(fderiv ℝ φ y (Pi.single j 1))) =
      -(∫ y in euclideanUnitBall,linearMatrix (fderiv ℝ u y) i j*φ y) := by
  let g:=fun y=>u y i*φ y
  let v:Vec3:=Pi.single j 1
  have hzero (y:Vec3) (hy:y∉tsupport φ):g =ᶠ[nhds y] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    simp [g,hz]
  have hglip:∀ y,LocalLipAt g y := by
    intro y
    by_cases hy:y∈tsupport φ
    · exact localLipMul (localLipComponent (hlip y (hs hy).1 (hs hy).2) i) (localLipAtContDiff hφ.contDiffAt)
    · exact localLipCongr (localLipAtContDiff (contDiffAt_const : ContDiffAt ℝ 1 (fun _:Vec3=>(0:ℝ)) y)) (hzero y hy)
  have hgsupp:HasCompactSupport g := hc.mul_left
  have hdiff' := (ae_restrict_iff' ballMeasurable).mp hdiff
  have hdg:∀ᵐ y ∂volume,DifferentiableAt ℝ g y := by
    filter_upwards [hdiff'] with y hy
    by_cases hy':y∈tsupport φ
    · exact (((hasFDerivAt_apply i (u y)).differentiableAt.comp y (hy (hs hy').1)).mul (hφ.differentiable le_rfl y))
    · exact (differentiableAt_const (c:=(0:ℝ))).congr_of_eventuallyEq (hzero y hy')
  obtain ⟨hgi,hgint⟩:=compactLocalLipIntegralDerivativeZero g v hglip hgsupp hdg
  have hprod : ∀ᵐ y ∂volume.restrict euclideanUnitBall,
      fderiv ℝ g y v=(u y i)*(fderiv ℝ φ y v)+linearMatrix (fderiv ℝ u y) i j*φ y := by
    filter_upwards [hdiff] with y hy
    have hu := (hasFDerivAt_apply i (u y)).comp y hy.hasFDerivAt
    have hv := (hφ.differentiable le_rfl y).hasFDerivAt
    have h:= (hu.mul hv).fderiv
    change fderiv ℝ g y=_ at h
    rw [h]
    simp [linearMatrix,v,ContinuousLinearMap.comp_apply]
    ring
  have houter : ∀ y∉euclideanUnitBall,fderiv ℝ g y v=0 := by
    intro y hy
    have hnot:y∉tsupport φ:=fun h=>hy (hs h).1
    have hz := (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) y).congr_of_eventuallyEq (hzero y hnot)
    rw [hz.fderiv]
    rfl
  have hballint : (∫ y in euclideanUnitBall,fderiv ℝ g y v)=0 := by
    rw [←integral_indicator ballMeasurable,←hgint]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y; by_cases hy:y∈euclideanUnitBall <;> simp [hy,houter]
  have hDφ:Continuous (fun y=>fderiv ℝ φ y v) := (hφ.continuous_fderiv le_rfl).clm_apply continuous_const
  have hDφc:HasCompactSupport (fun y=>fderiv ℝ φ y v) := (hc.fderiv ℝ).comp_left (g:=fun L:Vec3→L[ℝ]ℝ=>L v) rfl
  obtain ⟨M,hM⟩:=hDφc.exists_bound_of_continuous hDφ
  let a:=fun y=>u y i*(fderiv ℝ φ y v)
  let b:=fun y=>linearMatrix (fderiv ℝ u y) i j*φ y
  have ha:IntegrableOn a euclideanUnitBall volume := by
    refine (integrableOn_const (C:=M) ballFinite).mono' ((humeas i).mul hDφ.measurable).aestronglyMeasurable ?_
    filter_upwards [hunit] with y hy
    have h:=unitComponentBound (u y) hy i
    have hm:=hM y
    rw [Real.norm_eq_abs] at hm
    rw [show a y=u y i*(fderiv ℝ φ y v) by rfl,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul h hm (abs_nonneg _) (by norm_num)).trans_eq (one_mul M)
  have hbi:IntegrableOn b euclideanUnitBall volume := by
    apply (hgi.integrableOn.sub ha).congr
    filter_upwards [hprod] with y hy
    change fderiv ℝ g y v-a y=b y
    rw [hy]
    dsimp [a,b]
    ring
  have hsum: (∫ y in euclideanUnitBall,a y+b y)=0 := by
    rw [←hballint]
    apply integral_congr_ae
    filter_upwards [hprod] with y hy
    exact hy.symm
  rw [integral_add ha hbi] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

#print axioms localWeakGradientAwayOrigin
end OseenRecovery
