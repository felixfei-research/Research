import OseenActualOriginCutoff
open Real Set Filter MeasureTheory
noncomputable section
namespace OseenRecovery

theorem cutoffTestDerivative (n:ℕ) (φ:Vec3→ℝ) (hφ:ContDiff ℝ 1 φ) (y v:Vec3) :
    fderiv ℝ (cutoffTest n φ) y v = cutoff n y * fderiv ℝ φ y v + fderiv ℝ (cutoff n) y v * φ y := by
  have h := (((cutoff_smooth n).differentiable le_rfl y).hasFDerivAt.mul ((hφ.differentiable le_rfl y).hasFDerivAt)).fderiv
  change fderiv ℝ (cutoffTest n φ) y=_ at h
  rw [h]
  simp
  ring

theorem entryAbsFrob (J:Fin 3→Fin 3→ℝ) (i j:Fin 3) : |J i j|≤1+frobSq J := by
  have h0 : |J i j|≤1+(J i j)^2 := by
    rcases le_total 0 (J i j) with h|h
    · rw [abs_of_nonneg h]; nlinarith only [sq_nonneg (J i j-1)]
    · rw [abs_of_nonpos h]; nlinarith only [sq_nonneg (J i j+1)]
  apply h0.trans
  unfold frobSq vdot
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk] <;>
    nlinarith only [sq_nonneg (J 0 0),sq_nonneg (J 0 1),sq_nonneg (J 0 2),sq_nonneg (J 1 0),sq_nonneg (J 1 1),sq_nonneg (J 1 2),sq_nonneg (J 2 0),sq_nonneg (J 2 1),sq_nonneg (J 2 2)]

set_option maxHeartbeats 1000000 in
theorem globalWeakGradientFromPunctured (u:Vec3→Vec3)
    (hlip:∀ y∈euclideanUnitBall,y≠0→LocalLipAt u y)
    (hdiff:∀ᵐ y ∂volume.restrict euclideanUnitBall,DifferentiableAt ℝ u y)
    (hunit:∀ᵐ y ∂volume.restrict euclideanUnitBall,vdot (u y) (u y)=1)
    (humeas:∀ i:Fin 3,Measurable (fun y=>u y i))
    (hJ:IntegrableOn (fun y=>frobSq (linearMatrix (fderiv ℝ u y))) euclideanUnitBall volume) :
    WeakGradientIdentity u (fun y=>linearMatrix (fderiv ℝ u y)) := by
  intro i j φ hφ hc hs
  let v:Vec3:=Pi.single j 1
  let J:=fun y=>linearMatrix (fderiv ℝ u y)
  let μ:=volume.restrict euclideanUnitBall
  let a:=fun y=>u y i*fderiv ℝ φ y v
  let b:=fun y=>J y i j*φ y
  let A:=fun n y=>u y i*fderiv ℝ (cutoffTest n φ) y v
  let B:=fun n y=>J y i j*cutoffTest n φ y
  have hDφ:Continuous (fun y=>fderiv ℝ φ y v):=(hφ.continuous_fderiv le_rfl).clm_apply continuous_const
  have hDφc:HasCompactSupport (fun y=>fderiv ℝ φ y v):=(hc.fderiv ℝ).comp_left (g:=fun L:Vec3→L[ℝ]ℝ=>L v) rfl
  obtain ⟨Q,hQ⟩:=hDφc.exists_bound_of_continuous hDφ
  obtain ⟨P,hP⟩:=hc.exists_bound_of_continuous hφ.continuous
  obtain ⟨C,hC,hcut⟩:=uniformCutoffDerivativeBound v
  have hQ0:0≤Q:=(norm_nonneg _).trans (hQ 0)
  have hP0:0≤P:=(norm_nonneg _).trans (hP 0)
  let Da:=fun y=>Q+C*P*radialPenalty y
  let Db:=fun y=>P*(1+frobSq (J y))
  have hDa:Integrable Da μ := (integrableOn_const (C:=Q) ballFinite).add (radialPenaltyIntegrable.const_mul (C*P))
  have hDb:Integrable Db μ := ((integrableOn_const (C:=(1:ℝ)) ballFinite).add hJ).const_mul P
  have hJmeas : Measurable (fun y=>J y i j):=
    (measurable_pi_apply i).comp ((show Continuous (fun L:Vec3→L[ℝ]Vec3=>L v) by fun_prop).measurable.comp (measurable_fderiv ℝ u))
  have hAmeas (n:ℕ):AEStronglyMeasurable (A n) μ :=
    ((humeas i).mul (((cutoffTest_smooth n hφ).continuous_fderiv le_rfl).clm_apply continuous_const).measurable).aestronglyMeasurable
  have hBmeas (n:ℕ):AEStronglyMeasurable (B n) μ :=
    (hJmeas.mul (cutoffTest_smooth n hφ).continuous.measurable).aestronglyMeasurable
  have hAbound(n:ℕ):∀ᵐ y ∂μ,‖A n y‖≤Da y := by
    filter_upwards [hunit,nonzeroAEBall,ae_restrict_mem ballMeasurable] with y hy hn hb
    have hu:=unitComponentBound (u y) hy i
    have hp:=hP y; rw [Real.norm_eq_abs] at hp
    have hq:=hQ y; rw [Real.norm_eq_abs] at hq
    have hχ:=cutoffBounds n y
    have hder:=hcut n y hb hn
    have hbound:|fderiv ℝ (cutoffTest n φ) y v|≤Da y := by
      rw [cutoffTestDerivative n φ hφ]
      calc
        _ ≤ |cutoff n y*fderiv ℝ φ y v|+|fderiv ℝ (cutoff n) y v*φ y|:=abs_add_le _ _
        _ ≤ 1*Q+(C*radialPenalty y)*P := by
          simp only [abs_mul,abs_of_nonneg hχ.1]
          exact add_le_add (mul_le_mul hχ.2 hq (abs_nonneg _) (by norm_num)) (mul_le_mul hder hp (abs_nonneg _) (by unfold radialPenalty; positivity))
        _ = _ := by unfold Da; ring
    rw [show A n y=u y i*fderiv ℝ (cutoffTest n φ) y v by rfl,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul hu hbound (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hBbound(n:ℕ):∀ᵐ y ∂μ,‖B n y‖≤Db y := by
    apply Filter.Eventually.of_forall
    intro y
    have hχ:=cutoffBounds n y
    have hp:=hP y; rw [Real.norm_eq_abs] at hp
    rw [show B n y=J y i j*(cutoff n y*φ y) by rfl,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hχ.1]
    calc
      _ ≤ (1+frobSq (J y))*(1*P):=mul_le_mul (entryAbsFrob _ i j) (mul_le_mul hχ.2 hp (abs_nonneg _) (by norm_num)) (mul_nonneg hχ.1 (abs_nonneg _)) (by linarith only [frobSq_nonneg (J y)])
      _ = _ := by unfold Db; ring
  have hAlim:∀ᵐ y ∂μ,Tendsto (fun n=>A n y) atTop (nhds (a y)) := by
    filter_upwards [nonzeroAEBall] with y hy
    apply tendsto_const_nhds.congr'
    filter_upwards [cutoffEventuallyOne y hy] with n hn
    simp [A,a,cutoffTestDerivative n φ hφ,hn.1,hn.2]
  have hBlim:∀ᵐ y ∂μ,Tendsto (fun n=>B n y) atTop (nhds (b y)) := by
    filter_upwards [nonzeroAEBall] with y hy
    apply tendsto_const_nhds.congr'
    filter_upwards [cutoffEventuallyOne y hy] with n hn
    simp [B,b,cutoffTest,hn.1]
  have ha:=tendsto_integral_filter_of_dominated_convergence Da (Filter.Eventually.of_forall hAmeas) (Filter.Eventually.of_forall hAbound) hDa hAlim
  have hb:=tendsto_integral_filter_of_dominated_convergence Db (Filter.Eventually.of_forall hBmeas) (Filter.Eventually.of_forall hBbound) hDb hBlim
  have he (n:ℕ):(∫ y,A n y ∂μ)=-(∫ y,B n y ∂μ) :=
    localWeakGradientAwayOrigin u hlip hdiff hunit humeas i j (cutoffTest n φ) (cutoffTest_smooth n hφ) (cutoffTest_compact n hc) (cutoffTest_support n hs)
  simp_rw [he] at ha
  exact tendsto_nhds_unique ha hb.neg

theorem actualH1 (T γ l0 l r r0 N:ℝ)
    (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi) (hN:2≤N) :
    H1Data (cartField T γ l0 l r r0 N) (Jcart T γ l0 l r r0 N) := by
  have hJ:=actualGradientSquareIntegrable T γ l0 l r r0 N hT hγ hp0 h1 h2 h3 hp1 hN
  exact ⟨actualFieldSquareIntegrable T γ l0 l r r0 N hT hγ h1 h2 h3 hN,hJ,
    globalWeakGradientFromPunctured _ (actualPuncturedBallLocalLip T γ l0 l r r0 N hT hγ hp0 h1 h2 h3 hp1 hN)
    (actualFieldDifferentiableAE T γ l0 l r r0 N hT hγ h1 h2 h3 hN)
    (actualFieldUnitAE T γ l0 l r r0 N hT hγ h1 h2 h3 hN)
    (cartComponentMeasurable T γ l0 l r r0 N hT hγ h1 h2 h3) hJ⟩

theorem actualRadialH1 : H1Data radialCartesian radialGradient := by
  have hlocal : ∀ y∈euclideanUnitBall,y≠0→LocalLipAt radialCartesian y:=fun y _ hy=>radialLocalLip y (ballRadiusPositive y hy)
  have hdiff:∀ᵐ y ∂volume.restrict euclideanUnitBall,DifferentiableAt ℝ radialCartesian y:=by
    filter_upwards [nonzeroAEBall] with y hy
    exact radialCartesian_diff y (ballRadiusPositive y hy).ne'
  have hunit:∀ᵐ y ∂volume.restrict euclideanUnitBall,vdot (radialCartesian y) (radialCartesian y)=1:=by
    filter_upwards [nonzeroAEBall] with y hy
    exact radialUnit y (ballRadiusPositive y hy).ne'
  have hm(i:Fin 3):Measurable (fun y=>radialCartesian y i):=by unfold radialCartesian; exact (measurable_pi_apply i).div radius_continuous.measurable
  exact ⟨radialFieldSquareIntegrable,radialGradientSquareIntegrable,
    globalWeakGradientFromPunctured _ hlocal hdiff hunit hm radialGradientSquareIntegrable⟩

#print axioms globalWeakGradientFromPunctured
#print axioms actualH1
#print axioms actualRadialH1
end OseenRecovery
