import OseenActualTaperChoice
import Mathlib.MeasureTheory.Integral.Prod

open Real Set MeasureTheory intervalIntegral Filter
noncomputable section
namespace OseenRecovery

theorem taper_measurable (l0 l r r0 : ℝ) : Measurable (taper l0 l r r0) := by
  unfold taper
  exact Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Iio (by fun_prop) (Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iio (by fun_prop) measurable_const)))

theorem taperSlope_measurable (l0 l r r0 : ℝ) : Measurable (taperSlope l0 l r r0) := by
  unfold taperSlope
  exact Measurable.ite measurableSet_Ioo measurable_const
    (Measurable.ite measurableSet_Ioo measurable_const measurable_const)

theorem paramExcess_measurable {X : Type*} [MeasurableSpace X]
    (h hp a d b bp ξ cotθ ε : X→ℝ)
    (hh:Measurable h) (hhp:Measurable hp) (ha:Measurable a) (hd:Measurable d)
    (hb:Measurable b) (hbp:Measurable bp) (hξ:Measurable ξ) (hcot:Measurable cotθ) (he:Measurable ε) :
    Measurable (fun x => excess ⟨h x,hp x,a x,d x,b x,bp x,ξ x,cotθ x⟩ (ε x)) := by
  simp only [excess,splay,bendR,bendθ,bendφ,At,Ct,BAθ,BCθ,Rt,BRθ,Bθ,Bαθ,B,Bt,
    R,A,C,radialAmp,radialComp,azimuthComp,α,αt,D,Dt]
  fun_prop

theorem angularDensity_measurable (h hp : ℝ→ℝ) (a d b bp N θ0 : ℝ)
    (hh:Measurable h) (hhp:Measurable hp) :
    Measurable (angularDensity h hp a d b bp N θ0) := by
  unfold angularDensity polarParams
  exact Real.continuous_sin.measurable.mul (paramExcess_measurable h hp _ _ _ _ _ _ _
    hh hhp measurable_const measurable_const measurable_const measurable_const (by fun_prop)
    (Real.continuous_cos.measurable.div Real.continuous_sin.measurable) measurable_const)

structure MeasurableTimeData (T : TimeData) : Prop where
  ma : Measurable T.a
  md : Measurable T.d
  mb : Measurable T.b
  mbp : Measurable T.bp

theorem timedAngular_measurable (T : TimeData) (h hp : ℝ→ℝ) (N θ0 l r : ℝ)
    (hlr:l≤r) (hT:MeasurableTimeData T) (hh:Measurable h) (hhp:Measurable hp) :
    Measurable (timedAngular T h hp N θ0 l r) := by
  have hjoint : Measurable (Function.uncurry (fun t θ => angularDensity h hp (T.a t) (T.d t) (T.b t) (T.bp t) N θ0 θ)) := by
    unfold Function.uncurry angularDensity polarParams
    exact (Real.continuous_sin.measurable.comp measurable_snd).mul
      (paramExcess_measurable (h ∘ Prod.snd) (hp ∘ Prod.snd) (T.a ∘ Prod.fst) (T.d ∘ Prod.fst)
        (T.b ∘ Prod.fst) (T.bp ∘ Prod.fst) _ _ _ (hh.comp measurable_snd) (hhp.comp measurable_snd)
        (hT.ma.comp measurable_fst) (hT.md.comp measurable_fst) (hT.mb.comp measurable_fst) (hT.mbp.comp measurable_fst)
        (by fun_prop) ((Real.continuous_cos.measurable.div Real.continuous_sin.measurable).comp measurable_snd) measurable_const)
  have hc := hjoint.stronglyMeasurable.integral_prod_right (ν:=volume.restrict (Ioc l r))
  have he : timedAngular T h hp N θ0 l r = (fun t => ∫ θ in Ioc l r,angularDensity h hp (T.a t) (T.d t) (T.b t) (T.bp t) N θ0 θ) := by
    funext t; exact intervalIntegral.integral_of_le hlr
  rw [he]
  exact hc.measurable

theorem flatMeanTime_measurable (T : TimeData) (hT : MeasurableTimeData T) :
    Measurable (fun t => flatMean (T.a t) (T.d t) (T.b t)) := by
  have hjoint : Measurable (Function.uncurry (fun t ξ => flatProfile (T.a t) (T.d t) (T.b t) ξ)) := by
    unfold Function.uncurry flatProfile
    have ha : Measurable (fun x : ℝ×ℝ => T.a x.1) := hT.ma.comp measurable_fst
    have hd : Measurable (fun x : ℝ×ℝ => T.d x.1) := hT.md.comp measurable_fst
    have hb : Measurable (fun x : ℝ×ℝ => T.b x.1) := hT.mb.comp measurable_fst
    fun_prop
  have hc := hjoint.stronglyMeasurable.integral_prod_right (ν:=volume.restrict (Ioc 0 (2*Real.pi)))
  have he : (fun t => flatMean (T.a t) (T.d t) (T.b t)) =
      (fun t => (∫ ξ in Ioc 0 (2*Real.pi),flatProfile (T.a t) (T.d t) (T.b t) ξ)/(2*Real.pi)) := by
    funext t; unfold flatMean; rw [intervalIntegral.integral_of_le (by positivity)]
  rw [he]
  exact hc.measurable.div_const _

-- Bounded measurable temporal data automatically give integrability with
-- the actual exponential weight, rather than an external time-integrability premise.
theorem integrableTimeBounded (f : ℝ→ℝ) (M : ℝ) (hf : Measurable f)
    (hM : ∀ t>0, |f t|≤M) :
    IntegrableOn (fun t => timeWeight t*f t) (Ioi (0:ℝ)) volume := by
  have ht : Measurable timeWeight := by unfold timeWeight; fun_prop
  have hmajor : IntegrableOn (fun t => M*timeWeight t) (Ioi (0:ℝ)) volume := timeWeight_integrable.const_mul M
  apply hmajor.mono' ((ht.mul hf).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht'
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0<timeWeight t from Real.exp_pos _),mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM t ht') (Real.exp_pos _).le

theorem weightedFlatIntegrable (T : TimeData) (K : ℝ) (hK:0≤K) (hT:MeasurableTimeData T)
    (hbound:∀ t>0, |T.a t|≤K ∧ |T.d t|≤K ∧ |T.b t|≤K) :
    IntegrableOn (fun t => timeWeight t*flatMean (T.a t) (T.d t) (T.b t)) (Ioi (0:ℝ)) volume := by
  apply integrableTimeBounded _ (flatBound K) (flatMeanTime_measurable T hT)
  intro t ht
  obtain ⟨ha,hd,hb⟩ := hbound t ht
  exact flatMean_bound _ _ _ _ (flatBound_nonneg _) (actualFlatBound K _ _ _ · hK ha hd hb)

theorem boundedAngularIntegrable (f : ℝ→ℝ) (M l r : ℝ) (hlr:l≤r) (hf:Measurable f)
    (hbound:∀ θ∈Icc l r, |f θ|≤M) : IntervalIntegrable f volume l r := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlr]
  have hmajor : IntegrableOn (fun _ : ℝ => M) (Ioc l r) volume := integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  apply hmajor.mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc l r) measurableSet_Ioc] with θ hθ
  rw [Real.norm_eq_abs]
  exact hbound θ ⟨hθ.1.le,hθ.2⟩

theorem angularDensity_abs_bound (h hp : ℝ→ℝ) (a d b bp N θ0 θ η K : ℝ)
    (hK:0≤K) (ha:|a|≤K) (hd:|d|≤K) (hb:|b|≤K) (hh:|h θ|≤1)
    (hc:|Real.cos θ/Real.sin θ|≤1)
    (he:|excess (polarParams h hp a d b bp N θ0 θ) N⁻¹ -
       (flatExcess (polarParams h hp a d b bp N θ0 θ)+curvature (polarParams h hp a d b bp N θ0 θ))|≤η) :
    |angularDensity h hp a d b bp N θ0 θ|≤flatBound K+8+η := by
  let p := polarParams h hp a d b bp N θ0 θ
  have hf := taperFlatBound p K hK hh ha hd hb
  have hc0 := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [←abs_pow,abs_of_nonneg (sq_nonneg _)] at hc0
  have hcp : curvature p≤8*(Real.cos θ/Real.sin θ)^2 := (curvatureBound p).2
  have hcpos := (curvatureBound p).1
  have he' : |excess p N⁻¹ - (flatExcess p+curvature p)|≤η := he
  have hE : |excess p N⁻¹| ≤ flatBound K+8+η := by
    calc
      _ = |(excess p N⁻¹ - (flatExcess p+curvature p))+(flatExcess p+curvature p)| := by congr 1; ring
      _ ≤ |excess p N⁻¹ - (flatExcess p+curvature p)|+|flatExcess p+curvature p| := abs_add_le _ _
      _ ≤ η+(|flatExcess p|+|curvature p|) := add_le_add he' (abs_add_le _ _)
      _ ≤ _ := by rw [abs_of_nonneg hcpos]; nlinarith only [hf,hcp,hc0]
  change |Real.sin θ*excess p N⁻¹|≤_
  rw [abs_mul]
  calc
    _ ≤ 1*(flatBound K+8+η) := mul_le_mul (Real.abs_sin_le_one _) hE (abs_nonneg _) (by norm_num)
    _ = _ := one_mul _

theorem timedAngular_integrable (T : TimeData) (h hp : ℝ→ℝ) (N θ0 l r η K : ℝ)
    (hlr:l≤r) (hK:0≤K) (hT:MeasurableTimeData T) (hh:Measurable h) (hhp:Measurable hp)
    (ht:∀ t>0,|T.a t|≤K ∧ |T.d t|≤K ∧ |T.b t|≤K)
    (htaper:∀ θ∈Icc l r,|h θ|≤1) (hc:∀ θ∈Icc l r,|Real.cos θ/Real.sin θ|≤1)
    (he:∀ t>0,∀ θ∈Icc l r,
      |excess (polarParams h hp (T.a t) (T.d t) (T.b t) (T.bp t) N θ0 θ) N⁻¹ -
       (flatExcess (polarParams h hp (T.a t) (T.d t) (T.b t) (T.bp t) N θ0 θ)+
       curvature (polarParams h hp (T.a t) (T.d t) (T.b t) (T.bp t) N θ0 θ))|≤η) :
    IntegrableOn (fun t => timeWeight t*timedAngular T h hp N θ0 l r t) (Ioi (0:ℝ)) volume := by
  apply integrableTimeBounded _ ((flatBound K+8+η)*|r-l|) (timedAngular_measurable T h hp N θ0 l r hlr hT hh hhp)
  intro t ht'
  obtain ⟨ha,hd,hb⟩:=ht t ht'
  unfold timedAngular
  rw [←Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro θ hθ
  rw [Real.norm_eq_abs]
  have hθ' : θ∈Icc l r := by rw [uIoc_of_le hlr] at hθ; exact ⟨hθ.1.le,hθ.2⟩
  exact angularDensity_abs_bound h hp _ _ _ _ N θ0 θ η K hK ha hd hb (htaper θ hθ') (hc θ hθ') (he t ht' θ hθ')

#print axioms timedAngular_measurable
#print axioms weightedFlatIntegrable
#print axioms timedAngular_integrable
end OseenRecovery
