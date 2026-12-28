import OseenActualBoundedDensity
import Mathlib.MeasureTheory.Integral.Pi
open Real Set MeasureTheory Filter intervalIntegral
noncomputable section
namespace OseenRecovery

theorem aeCoordinateNe (i:Fin 3) (a:ℝ) : ∀ᵐ x:Vec3 ∂volume,x i≠a := by
  rw [ae_iff]; simp only [not_ne_iff]
  rw [volume_pi]
  exact Measure.pi_eval_preimage_null (fun _ : Fin 3=>(volume:Measure ℝ)) (i:=i) (s:={a}) (by simp)

theorem aeRegularChart (T γ l0 l r r0:ℝ) :
    ∀ᵐ x:Vec3 ∂volume.restrict chartDomain,x∈regularChart T γ l0 l r r0 := by
  have ha : ∀ᵐ x:Vec3 ∂volume,x 0≠32 ∧ x 0≠T ∧ x 0≠T+γ ∧ x 1≠l0 ∧ x 1≠l ∧ x 1≠r ∧ x 1≠r0 := by
    filter_upwards [aeCoordinateNe 0 32,aeCoordinateNe 0 T,aeCoordinateNe 0 (T+γ),aeCoordinateNe 1 l0,aeCoordinateNe 1 l,aeCoordinateNe 1 r,aeCoordinateNe 1 r0]
      with x h32 hT hγ h0 hl hr h4
    exact ⟨h32,hT,hγ,h0,hl,hr,h4⟩
  have hb : ∀ᵐ x:Vec3 ∂volume.restrict chartDomain,
    x 0≠32 ∧ x 0≠T ∧ x 0≠T+γ ∧ x 1≠l0 ∧ x 1≠l ∧ x 1≠r ∧ x 1≠r0 := ae_restrict_of_ae ha
  filter_upwards [ae_restrict_mem chartDomain_measurable,hb] with x hx h
  exact ⟨hx,h⟩

def triEquiv : Vec3 ≃ᵐ ℝ×ℝ×ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3=>ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)

theorem triEquiv_apply (x:Vec3) : triEquiv x=(x 0,x 1,x 2) := rfl

def tripleVolume : Measure (ℝ×ℝ×ℝ) :=
  (volume:Measure ℝ).prod ((volume:Measure ℝ).prod (volume:Measure ℝ))

theorem triEquiv_measurePreserving : MeasurePreserving triEquiv volume tripleVolume := by
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin 3=>(volume:Measure ℝ)) 0
  have h2 := (MeasurePreserving.id (volume:Measure ℝ)).prod (measurePreserving_finTwoArrow (volume:Measure ℝ))
  rw [volume_pi]
  exact h2.comp h1

def chartProduct : Set (ℝ×ℝ×ℝ) := Ioi 0 ×ˢ (Ioo 0 Real.pi ×ˢ Ioo 0 (2*Real.pi))
theorem chartProduct_measurable : MeasurableSet chartProduct := measurableSet_Ioi.prod (measurableSet_Ioo.prod measurableSet_Ioo)
theorem triPreimage : triEquiv ⁻¹' chartProduct=chartDomain := by ext x; simp [triEquiv_apply,chartProduct,chartDomain,and_assoc]
theorem triRestricted : MeasurePreserving triEquiv (volume.restrict chartDomain) (tripleVolume.restrict chartProduct) := by
  simpa only [triPreimage] using triEquiv_measurePreserving.restrict_preimage chartProduct_measurable

def timedDensity (T γ l0 l r r0 N t θ:ℝ) :=
  timeWeight t*angularDensity (taper l0 l r r0) (taperSlope l0 l r r0)
    (scheduleA T t) (scheduleD T t) (scheduleB T γ t) (scheduleBp T γ t) N (Real.pi/2) θ

theorem timedDensity_measurable (T γ l0 l r r0 N:ℝ) :
    Measurable (fun z:ℝ×ℝ×ℝ=>timedDensity T γ l0 l r r0 N z.1 z.2.1) := by
  have hT := schedule_measurable T γ
  have h := taper_measurable l0 l r r0
  have hp := taperSlope_measurable l0 l r r0
  have ht : Measurable (fun z:ℝ×ℝ×ℝ=>timeWeight z.1) := by unfold timeWeight; fun_prop
  unfold timedDensity angularDensity polarParams
  have hθ : Measurable (fun z:ℝ×ℝ×ℝ=>z.2.1) := measurable_fst.comp measurable_snd
  have hf : Measurable (fun z:ℝ×ℝ×ℝ=>z.1) := measurable_fst
  apply ht.mul
  apply (Real.continuous_sin.measurable.comp hθ).mul
  exact paramExcess_measurable _ _ _ _ _ _ _ _ _ (h.comp hθ) (hp.comp hθ)
    (hT.ma.comp hf) (hT.md.comp hf) (hT.mb.comp hf) (hT.mbp.comp hf)
    (by fun_prop) ((Real.continuous_cos.measurable.div Real.continuous_sin.measurable).comp hθ) measurable_const

theorem timedDensity_integrable (T γ l0 l r r0 N:ℝ)
    (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi) (hN:2≤N) :
    IntegrableOn (fun z:ℝ×ℝ×ℝ=>timedDensity T γ l0 l r r0 N z.1 z.2.1) chartProduct tripleVolume := by
  obtain ⟨M,hM,hbound⟩ := boundedActualDensity T γ l0 l r r0 N hT hγ hp0 h1 h2 h3 hp1 hN
  let μt := (volume:Measure ℝ).restrict (Ioi 0)
  let μθ := (volume:Measure ℝ).restrict (Ioo 0 Real.pi)
  let μφ := (volume:Measure ℝ).restrict (Ioo 0 (2*Real.pi))
  have hμ : tripleVolume.restrict chartProduct = μt.prod (μθ.prod μφ) := by
    unfold tripleVolume chartProduct μt μθ μφ
    rw [Measure.prod_restrict,Measure.prod_restrict]
  letI : IsFiniteMeasure μθ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  letI : IsFiniteMeasure μφ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hm : Integrable (fun z:ℝ×ℝ×ℝ=>timeWeight z.1*M) (μt.prod (μθ.prod μφ)) :=
    timeWeight_integrable.prod_mul (integrable_const M)
  have hm' : Integrable (fun z:ℝ×ℝ×ℝ=>timeWeight z.1*M) (tripleVolume.restrict chartProduct) := by rwa [hμ]
  apply hm'.mono' (timedDensity_measurable T γ l0 l r r0 N).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=tripleVolume) chartProduct_measurable] with z hz
  have ht : 0<z.1 := hz.1
  rw [Real.norm_eq_abs]
  unfold timedDensity
  rw [abs_mul,abs_of_nonneg (show 0≤timeWeight z.1 from (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left (hbound z.1 ht z.2.1) (Real.exp_pos _).le

theorem angleOutsideZero (T γ l0 l r r0 N t θ:ℝ) (h1:l0<l) (h2:l<r) (h3:r<r0)
    (h:θ≤l0 ∨ r0≤θ) :
    angularDensity (taper l0 l r r0) (taperSlope l0 l r r0)
      (scheduleA T t) (scheduleD T t) (scheduleB T γ t) (scheduleBp T γ t) N (Real.pi/2) θ=0 := by
  unfold angularDensity
  rw [excess_outside_taper _ _ (taperOutside l0 l r r0 θ h1 h2 h3 h),mul_zero]

theorem timedChartIntegral (T γ l0 l r r0 N:ℝ)
    (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi) (hN:2≤N) :
    (∫ x in chartDomain, timedDensity T γ l0 l r r0 N (x 0) (x 1)) =
      (2*Real.pi)*physicalAngularEnergy (schedule T γ) (taper l0 l r r0) (taperSlope l0 l r r0) N (Real.pi/2) l0 r0 := by
  let f:=fun z:ℝ×ℝ×ℝ=>timedDensity T γ l0 l r r0 N z.1 z.2.1
  have htri := triRestricted.integral_comp triEquiv.measurableEmbedding f
  change (∫ x in chartDomain,f (triEquiv x)) = ∫ z in chartProduct,f z ∂tripleVolume at htri
  simp only [triEquiv_apply] at htri
  change (∫ x in chartDomain,timedDensity T γ l0 l r r0 N (x 0) (x 1)) = _ 
  rw [htri]
  have hi := timedDensity_integrable T γ l0 l r r0 N hT hγ hp0 h1 h2 h3 hp1 hN
  have hp : IntegrableOn f (Ioi 0 ×ˢ (Ioo 0 Real.pi ×ˢ Ioo 0 (2*Real.pi))) ((volume:Measure ℝ).prod ((volume:Measure ℝ).prod (volume:Measure ℝ))) := hi
  change (∫ z in Ioi 0 ×ˢ (Ioo 0 Real.pi ×ˢ Ioo 0 (2*Real.pi)),f z ∂((volume:Measure ℝ).prod ((volume:Measure ℝ).prod (volume:Measure ℝ))))=_
  rw [setIntegral_prod f hp]
  have hInner (t:ℝ) :
      (∫ z in (Ioo 0 Real.pi ×ˢ Ioo 0 (2*Real.pi)), f (t,z) ∂((volume:Measure ℝ).prod (volume:Measure ℝ))) =
      (2*Real.pi)*(timeWeight t*timedAngular (schedule T γ) (taper l0 l r r0) (taperSlope l0 l r r0) N (Real.pi/2) l0 r0 t) := by
    rw [←Measure.prod_restrict]
    let g:=fun θ=>timedDensity T γ l0 l r r0 N t θ
    have he : (fun z:ℝ×ℝ=>f (t,z))=(fun z:ℝ×ℝ=>g z.1*(1:ℝ)) := by funext z; simp [f,g]
    rw [he,MeasureTheory.integral_prod_mul (μ:=volume.restrict (Ioo 0 Real.pi)) (ν:=volume.restrict (Ioo 0 (2*Real.pi))) g (fun _ : ℝ=>(1:ℝ)),MeasureTheory.integral_const,measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,mul_one]
    have hsub : Ioc l0 r0 ⊆ Ioo 0 Real.pi := fun θ hx=>⟨hp0.trans hx.1,hx.2.trans_lt hp1⟩
    have heq : (∫ θ in Ioo 0 Real.pi,g θ)=∫ θ in Ioc l0 r0,g θ := by
      apply setIntegral_eq_of_subset_of_ae_diff_eq_zero measurableSet_Ioo.nullMeasurableSet hsub
      filter_upwards with θ hx
      have ho : θ≤l0 ∨ r0≤θ := by
        by_contra h; push_neg at h
        exact hx.2 ⟨h.1,h.2.le⟩
      dsimp [g,timedDensity]
      rw [angleOutsideZero T γ l0 l r r0 N t θ h1 h2 h3 ho,mul_zero]
    rw [heq]
    dsimp [g,timedDensity]
    rw [MeasureTheory.integral_const_mul,←intervalIntegral.integral_of_le (h1.le.trans (h2.le.trans h3.le))]
    unfold timedAngular schedule
    ring
  simp_rw [hInner]
  rw [MeasureTheory.integral_const_mul]
  rfl

theorem fullCartesianEnergyEquality (T γ l0 l r r0 N:ℝ)
    (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi) (hN:2≤N) :
    (∫ y in euclideanUnitBall, cartSplayBendExcess T γ l0 l r r0 N y) =
      (2*Real.pi)*physicalAngularEnergy (schedule T γ) (taper l0 l r r0) (taperSlope l0 l r r0) N (Real.pi/2) l0 r0 := by
  rw [fullBallChangeOfVariables]
  rw [←timedChartIntegral T γ l0 l r r0 N hT hγ hp0 h1 h2 h3 hp1 hN]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [aeRegularChart T γ l0 l r r0] with x hx
  have hE := cartPointwiseEnergy T γ l0 l r r0 N x hT hγ h1 h2 h3 hN hx
  unfold timedDensity timeWeight angularDensity
  change (Real.exp (-(x 0)))^3*Real.sin (x 1)*cartSplayBendExcess T γ l0 l r r0 N (chartMap x)=
    Real.exp (-(x 0))*(Real.sin (x 1)*excess (physicalParams T γ l0 l r r0 N (x 0) (x 1)) N⁻¹)
  rw [←hE]; ring

#print axioms fullCartesianEnergyEquality
end OseenRecovery
