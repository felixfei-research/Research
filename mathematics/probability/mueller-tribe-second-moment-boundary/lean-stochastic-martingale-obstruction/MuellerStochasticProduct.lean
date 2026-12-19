import MuellerMartingaleScalar
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace MuellerMartingale
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

structure ScalarTest (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ) where
  obs : Ω→ℝ→ℝ
  drift : Ω→ℝ→ℝ
  mart : Ω→ℝ→ℝ
  bracket : Ω→ℝ→ℝ
  m₀ : ℝ
  obsMeas : Measurable (Function.uncurry obs)
  driftMeas : Measurable (Function.uncurry drift)
  martEnvelope : Ω→ℝ
  doob : ∀ᵐ x ∂μ, ∀ t∈Icc 0 T, |mart x t|≤martEnvelope x
  doobSquare : Integrable (fun x => martEnvelope x^2) μ
  weakDrift : ∀ᵐ x ∂μ, ∀ t∈Icc 0 T,
    obs x t=m₀+(1/2)*(∫ s in (0:ℝ)..t,drift x s)+mart x t
  driftSecond : ∀ᵐ t ∂timeMeasure T, Integrable (fun x => drift x t^2) μ
  driftSecondTime : Integrable (fun t => ∫ x,drift x t^2 ∂μ) (timeMeasure T)
  bracketIntegrable : ∀ t∈Icc 0 T, Integrable (fun x => bracket x t) μ
  bracketNonneg : ∀ t∈Icc 0 T, ∀ᵐ x ∂μ, 0≤bracket x t

theorem square_joint_of_time_second_moments (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ)
    (u : Ω→ℝ→ℝ) (hm : Measurable (Function.uncurry u))
    (hSec : ∀ᵐ t ∂timeMeasure T, Integrable (fun x => u x t^2) μ)
    (hTime : Integrable (fun t => ∫ x,u x t^2 ∂μ) (timeMeasure T)) :
    Integrable (fun z : Ω×ℝ => u z.1 z.2^2) (μ.prod (timeMeasure T)) := by
  have hm' : Measurable (fun z : Ω×ℝ => u z.1 z.2^2) := hm.pow_const 2
  apply (integrable_prod_iff' hm'.aestronglyMeasurable).2
  refine ⟨hSec,?_⟩
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (u _ _))] using hTime

def ScalarTest.envelopeSq {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℝ}
    (A : ScalarTest μ T) (x : Ω) : ℝ :=
  3*(A.m₀^2+(T/4)*(∫ s,A.drift x s^2 ∂timeMeasure T)+A.martEnvelope x^2)

theorem ScalarTest.driftSquareJoint {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℝ}
    (A : ScalarTest μ T) : Integrable (fun z : Ω×ℝ => A.drift z.1 z.2^2) (μ.prod (timeMeasure T)) :=
  square_joint_of_time_second_moments μ T A.drift A.driftMeas A.driftSecond A.driftSecondTime

theorem ScalarTest.envelopeSq_integrable {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℝ}
    (A : ScalarTest μ T) :
    Integrable A.envelopeSq μ :=
  (((integrable_const _).add ((A.driftSquareJoint.integral_prod_left).const_mul _)).add A.doobSquare).const_mul _

theorem nonnegative_square_implies_integrable_on_time {T : ℝ} (f : ℝ→ℝ)
    (hm : AEStronglyMeasurable f (timeMeasure T))
    (h : Integrable (fun x => f x^2) (timeMeasure T)) :
    Integrable f (timeMeasure T) := by
  letI : IsFiniteMeasure (timeMeasure T) := by unfold timeMeasure; infer_instance
  apply ((integrable_const 1).add h).mono' hm
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs]
  change |f x| ≤ 1+f x^2
  by_cases hx : 0≤f x
  · rw [abs_of_nonneg hx]; nlinarith [sq_nonneg (f x-1)]
  · rw [abs_of_neg (lt_of_not_ge hx)]; nlinarith [sq_nonneg (f x+1)]

theorem ScalarTest.envelope_controls_path {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℝ}
    (A : ScalarTest μ T) (hT : 0≤T) :
    ∀ᵐ x ∂μ, ∀ t∈Icc 0 T, A.obs x t^2≤A.envelopeSq x := by
  letI : IsFiniteMeasure (timeMeasure T) := by unfold timeMeasure; infer_instance
  filter_upwards [A.driftSquareJoint.prod_right_ae,A.doob,A.weakDrift] with x hx hDoob hWeak
  apply scalar_path_square_envelope hT _ _ _ _ _ hDoob hWeak
  · apply nonnegative_square_implies_integrable_on_time
    exact (A.driftMeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    exact hx
  · exact hx

theorem ScalarTest.obs_sq_fixed {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℝ}
    (A : ScalarTest μ T) (hT : 0≤T) {t : ℝ} (ht : t∈Icc 0 T) :
    Integrable (fun x => A.obs x t^2) μ := by
  apply A.envelopeSq_integrable.mono'
  · exact ((A.obsMeas.comp (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable
  · filter_upwards [A.envelope_controls_path hT] with x hx
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (A.obs x t))] using hx t ht

theorem ScalarTest.obs_sq_joint {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℝ}
    (A : ScalarTest μ T) (hT : 0≤T) {t : ℝ} (ht : t∈Icc 0 T) :
    Integrable (fun z : Ω×ℝ => A.obs z.1 z.2^2) (μ.prod (timeMeasure t)) := by
  letI : IsFiniteMeasure (timeMeasure t) := by unfold timeMeasure; infer_instance
  have hEnv : Integrable (fun z : Ω×ℝ => A.envelopeSq z.1) (μ.prod (timeMeasure t)) :=
    A.envelopeSq_integrable.comp_fst (timeMeasure t)
  apply hEnv.mono' (A.obsMeas.pow_const 2).aestronglyMeasurable
  have hx := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := timeMeasure t)).ae
    (A.envelope_controls_path hT)
  have hs := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := timeMeasure t)).ae
    (ae_restrict_mem (μ:=volume) (s:=Ioc 0 t) measurableSet_Ioc)
  filter_upwards [hx,hs] with z h₁ h₂
  have h₂' : z.2∈Icc (0:ℝ) T := ⟨h₂.1.le,h₂.2.trans ht.2⟩
  change ‖A.obs z.1 z.2^2‖≤A.envelopeSq z.1
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (A.obs z.1 z.2))] using h₁ z.2 h₂'

end
end MuellerMartingale
