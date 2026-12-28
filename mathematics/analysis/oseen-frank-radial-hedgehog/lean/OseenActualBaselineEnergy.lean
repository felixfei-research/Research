import OseenActualIntegratedEnergy
open Real Set MeasureTheory intervalIntegral
noncomputable section
namespace OseenRecovery

def radialPenalty (y:Vec3) := 4/(radius y)^2

theorem radialPenaltyChart (x:Vec3) :
    (Real.exp (-(x 0)))^3*Real.sin (x 1)*radialPenalty (chartMap x) =
      4*Real.exp (-(x 0))*Real.sin (x 1) := by
  unfold radialPenalty
  rw [radiusChart]
  field_simp [(Real.exp_pos (-(x 0))).ne']
  <;> ring

theorem radialPenaltyIntegral :
    (∫ y in euclideanUnitBall,radialPenalty y)=16*Real.pi := by
  rw [fullBallChangeOfVariables]
  simp_rw [radialPenaltyChart]
  let g := fun z:ℝ×ℝ×ℝ => 4*Real.exp (-z.1)*Real.sin z.2.1
  have h := triRestricted.integral_comp triEquiv.measurableEmbedding g
  change (∫ x in chartDomain,g (triEquiv x))=∫ z in chartProduct,g z ∂tripleVolume at h
  simp only [triEquiv_apply] at h
  change (∫ x in chartDomain,g (x 0,x 1,x 2))=_
  rw [h]
  unfold chartProduct tripleVolume
  rw [←Measure.prod_restrict,←Measure.prod_restrict]
  have hg : g = (fun z:ℝ×ℝ×ℝ=>(4*Real.exp (-z.1))*(Real.sin z.2.1*1)) := by funext z; simp [g]
  rw [hg,MeasureTheory.integral_prod_mul (μ:=volume.restrict (Ioi 0)) (ν:=(volume.restrict (Ioo 0 Real.pi)).prod (volume.restrict (Ioo 0 (2*Real.pi)))) (fun t:ℝ=>4*Real.exp (-t)) (fun z:ℝ×ℝ=>Real.sin z.1*1),
    MeasureTheory.integral_prod_mul (μ:=volume.restrict (Ioo 0 Real.pi)) (ν:=volume.restrict (Ioo 0 (2*Real.pi))) Real.sin (fun _ : ℝ=>(1:ℝ)),
    MeasureTheory.integral_const,measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,mul_one,MeasureTheory.integral_const_mul]
  have htime : (∫ t in Ioi (0:ℝ),Real.exp (-t))=1 := timeWeight_total
  rw [htime,setIntegral_congr_set (f:=Real.sin) (Ioo_ae_eq_Ioc (μ:=volume) (a:=0) (b:=Real.pi)),←intervalIntegral.integral_of_le Real.pi_pos.le]
  have hs : (∫ θ in 0..Real.pi,Real.sin θ)=2 := by
    have hd (x:ℝ) : HasDerivAt (fun y=>-Real.cos y) (Real.sin x) x := by simpa using (Real.hasDerivAt_cos x).neg
    rw [integral_eq_sub_of_hasDerivAt (fun x _=>hd x) (Real.continuous_sin.intervalIntegrable (μ:=volume) 0 Real.pi)]
    norm_num
  rw [hs]; ring

theorem chartPenaltyIntegrable :
    IntegrableOn (fun x:Vec3=>4*Real.exp (-(x 0))*Real.sin (x 1)) chartDomain volume := by
  let μt := (volume:Measure ℝ).restrict (Ioi 0)
  let μθ := (volume:Measure ℝ).restrict (Ioo 0 Real.pi)
  let μφ := (volume:Measure ℝ).restrict (Ioo 0 (2*Real.pi))
  let f:=fun z:ℝ×ℝ×ℝ=>4*Real.exp (-z.1)*Real.sin z.2.1
  have hμ : tripleVolume.restrict chartProduct = μt.prod (μθ.prod μφ) := by unfold tripleVolume chartProduct μt μθ μφ; rw [Measure.prod_restrict,Measure.prod_restrict]
  letI : IsFiniteMeasure μθ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  letI : IsFiniteMeasure μφ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have ht : Integrable (fun t=>4*Real.exp (-t)) μt := timeWeight_integrable.const_mul 4
  have hs : Integrable Real.sin μθ := by
    apply (integrable_const (1:ℝ)).mono' Real.continuous_sin.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x=>by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one x)
  have hi : Integrable (fun z:ℝ×ℝ=>Real.sin z.1*(1:ℝ)) (μθ.prod μφ) := hs.prod_mul (integrable_const 1)
  have hfi : Integrable f (tripleVolume.restrict chartProduct) := by
    rw [hμ]
    have h := ht.prod_mul hi
    simpa [f] using h
  have hm : Measurable f := by unfold f; fun_prop
  have h := (triRestricted.integrable_comp hm.aestronglyMeasurable).2 hfi
  exact h.congr (Filter.Eventually.of_forall (fun x=>by simp [f,Function.comp_apply,triEquiv_apply]))

theorem radialPenaltyIntegrable : IntegrableOn radialPenalty euclideanUnitBall volume := by
  have h := chartPenaltyIntegrable
  have h' : IntegrableOn (fun x=>|(chartDerivative x).det| • radialPenalty (chartMap x)) chartDomain volume := by
    apply h.congr
    filter_upwards [ae_restrict_mem chartDomain_measurable] with x hx
    have hs:0≤Real.sin (x 1) := (Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2.1).le
    rw [chartDerivativeDet,neg_mul,abs_neg,abs_of_nonneg (mul_nonneg (by positivity) hs),smul_eq_mul,radialPenaltyChart]
  have hI := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume chartDomain_measurable
    (fun x _=>(chart_hasFDerivAt x).hasFDerivWithinAt) chartMap_injOn radialPenalty).2 h'
  exact IntegrableOn.congr_set_ae hI chartImage_ae_ball.symm

theorem cartExcessIntegrable (T γ l0 l r r0 N:ℝ)
    (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi) (hN:2≤N) :
    IntegrableOn (cartSplayBendExcess T γ l0 l r r0 N) euclideanUnitBall volume := by
  let f:=fun z:ℝ×ℝ×ℝ=>timedDensity T γ l0 l r r0 N z.1 z.2.1
  have hi := timedDensity_integrable T γ l0 l r r0 N hT hγ hp0 h1 h2 h3 hp1 hN
  have hm := timedDensity_measurable T γ l0 l r r0 N
  have hc := (triRestricted.integrable_comp hm.aestronglyMeasurable).2 hi
  have h' : IntegrableOn (fun x=>|(chartDerivative x).det| • cartSplayBendExcess T γ l0 l r r0 N (chartMap x)) chartDomain volume := by
    apply hc.congr
    filter_upwards [aeRegularChart T γ l0 l r r0] with x hx
    have hs:0≤Real.sin (x 1) := (Real.sin_pos_of_pos_of_lt_pi hx.1.2.1 hx.1.2.2.1).le
    have hE := cartPointwiseEnergy T γ l0 l r r0 N x hT hγ h1 h2 h3 hN hx
    rw [chartDerivativeDet,neg_mul,abs_neg,abs_of_nonneg (mul_nonneg (by positivity) hs),smul_eq_mul]
    change timedDensity T γ l0 l r r0 N (x 0) (x 1) = _
    unfold timedDensity timeWeight angularDensity
    change Real.exp (-(x 0))*(Real.sin (x 1)*excess (physicalParams T γ l0 l r r0 N (x 0) (x 1)) N⁻¹)=_
    rw [←hE]; ring
  have hI := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume chartDomain_measurable
    (fun x _=>(chart_hasFDerivAt x).hasFDerivWithinAt) chartMap_injOn (cartSplayBendExcess T γ l0 l r r0 N)).2 h'
  exact IntegrableOn.congr_set_ae hI chartImage_ae_ball.symm

def cartEnergyDensity (T γ l0 l r r0 N:ℝ) (y:Vec3) : ℝ :=
  let J:=Jcart T γ l0 l r r0 N y
  let u:=cartField T γ l0 l r r0 N y
  (divcart J)^2+8*vdot (cross3 u (curl3 J)) (cross3 u (curl3 J))

theorem cartEnergyEquality (T γ l0 l r r0 N:ℝ)
    (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi) (hN:2≤N) :
    (∫ y in euclideanUnitBall,cartEnergyDensity T γ l0 l r r0 N y) =
      16*Real.pi+(2*Real.pi)*physicalAngularEnergy (schedule T γ) (taper l0 l r r0) (taperSlope l0 l r r0) N (Real.pi/2) l0 r0 := by
  have heq : cartEnergyDensity T γ l0 l r r0 N =
    (fun y=>cartSplayBendExcess T γ l0 l r r0 N y+radialPenalty y) := by
    funext y; unfold cartEnergyDensity cartSplayBendExcess radialPenalty; dsimp only; ring
  rw [heq,MeasureTheory.integral_add (cartExcessIntegrable T γ l0 l r r0 N hT hγ hp0 h1 h2 h3 hp1 hN) radialPenaltyIntegrable,
    fullCartesianEnergyEquality T γ l0 l r r0 N hT hγ hp0 h1 h2 h3 hp1 hN,radialPenaltyIntegral]
  ring

#print axioms radialPenaltyIntegral
#print axioms cartEnergyEquality
end OseenRecovery
