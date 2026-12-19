import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace MuellerMartingale
noncomputable section
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

theorem integrable_product_of_square (μ : Measure X) (u v : X→ℝ)
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hu2 : Integrable (fun x => u x^2) μ) (hv2 : Integrable (fun x => v x^2) μ) :
    Integrable (fun x => u x*v x) μ := by
  apply ((hu2.add hv2).div_const 2).mono' (hu.mul hv)
  apply Filter.Eventually.of_forall
  intro x
  change ‖u x*v x‖≤(u x^2+v x^2)/2
  rw [Real.norm_eq_abs,abs_mul]
  have h := sq_nonneg (|u x|-|v x|)
  rw [sub_sq,sq_abs,sq_abs] at h
  linarith

theorem integrable_BDG_majorant (μ : Measure Ω) (sup bracket root : Ω→ℝ)
    (hS : AEStronglyMeasurable sup μ) (hS2 : Integrable (fun x => sup x^2) μ)
    (hB : Integrable bracket μ) (hB0 : ∀ᵐ x ∂μ,0≤bracket x)
    (hR : AEStronglyMeasurable root μ)
    (hBound : ∀ᵐ x ∂μ, |root x|≤|sup x| * Real.sqrt (bracket x)) :
    Integrable root μ := by
  have hSqrt : AEStronglyMeasurable (fun x => Real.sqrt (bracket x)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hB.aestronglyMeasurable
  have hSq : Integrable (fun x => (Real.sqrt (bracket x))^2) μ := by
    apply hB.congr
    filter_upwards [hB0] with x hx
    exact (Real.sq_sqrt hx).symm
  apply (integrable_product_of_square μ (fun x => ‖sup x‖) _ hS.norm hSqrt
    (by simpa only [Real.norm_eq_abs,sq_abs] using hS2) hSq).mono' hR
  simpa only [Real.norm_eq_abs] using hBound

def timeMeasure (t : ℝ) : Measure ℝ := volume.restrict (Ioc 0 t)
instance (t : ℝ) : IsFiniteMeasure (timeMeasure t) := by unfold timeMeasure; infer_instance

theorem Cauchy_schwarz_constant_finite (μ : Measure X) [IsFiniteMeasure μ] (f : X→ℝ)
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x^2) μ) :
    (∫ x, f x ∂μ)^2≤μ.real univ*(∫ x,f x^2 ∂μ) := by
  let M := μ.real univ
  let c := (∫ x,f x ∂μ)/M
  have hM : 0≤M := measureReal_nonneg
  by_cases h : M=0
  · have hμ : μ=0 := by
      apply Measure.measure_univ_eq_zero.1
      exact ((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right (measure_lt_top μ univ).ne
    simp [hμ]
  · have hM' : 0<M := lt_of_le_of_ne hM (Ne.symm h)
    have hpos : 0≤∫ x, (f x-c)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    simp_rw [sub_sq] at hpos
    have hI : Integrable (fun x => 2*f x*c) μ := (hf.const_mul _).mul_const _
    change 0≤∫ x, ((fun x => f x^2)-(fun x => 2*f x*c)) x+c^2 ∂μ at hpos
    rw [integral_add (hf2.sub hI) (integrable_const _)] at hpos
    simp only [Pi.sub_apply] at hpos
    rw [integral_sub hf2 hI,integral_mul_const,integral_const_mul,integral_const,smul_eq_mul] at hpos
    apply (le_of_sub_nonneg)
    have hh := mul_nonneg hM (show 0≤(∫ x,f x^2 ∂μ)-
      (2*(∫ x,f x ∂μ))*c+M*c^2 from hpos)
    have hMC : M*c=∫ x,f x ∂μ := by unfold c; field_simp
    nlinarith [congrArg (fun x : ℝ => x*c) hMC,
      congrArg (fun x : ℝ => x*(∫ x,f x ∂μ)) hMC]

theorem actual_time_drift_CS (T t : ℝ) (hT : 0≤T) (ht : t∈Icc 0 T)
    (f : ℝ→ℝ) (hf : Integrable f (timeMeasure T))
    (hf2 : Integrable (fun s => f s^2) (timeMeasure T)) :
    (∫ s in (0:ℝ)..t,f s)^2 ≤ T*(∫ s,f s^2 ∂timeMeasure T) := by
  have hsub : Ioc (0:ℝ) t ⊆ Ioc 0 T := fun _ h => ⟨h.1,h.2.trans ht.2⟩
  have hf' : Integrable f (timeMeasure t) := hf.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hf2' : Integrable (fun s => f s^2) (timeMeasure t) :=
    hf2.mono_measure (Measure.restrict_mono hsub le_rfl)
  rw [intervalIntegral.integral_of_le ht.1]
  have he : (timeMeasure t).real univ=t := by
    rw [timeMeasure,Measure.real_def,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
      ENNReal.toReal_ofReal ht.1]
  letI : IsFiniteMeasure (timeMeasure t) := by unfold timeMeasure; infer_instance
  have h := Cauchy_schwarz_constant_finite (timeMeasure t) f hf' hf2'
  rw [he] at h
  have hI := setIntegral_mono_set hf2 (Filter.Eventually.of_forall fun x => sq_nonneg (f x))
    (Filter.Eventually.of_forall hsub)
  have hj : 0≤∫ s,f s^2 ∂timeMeasure T := integral_nonneg fun x => sq_nonneg _
  exact h.trans (mul_le_mul ht.2 hI (integral_nonneg fun x => sq_nonneg _) hT)

theorem scalar_path_square_envelope {T : ℝ} (hT : 0≤T) (u diff mart : ℝ→ℝ) (M m : ℝ)
    (hDoob : ∀ t∈Icc 0 T, |mart t|≤M)
    (hWeak : ∀ t∈Icc 0 T, u t=m+(1/2)*(∫ s in (0:ℝ)..t,diff s)+mart t)
    (hD : Integrable diff (timeMeasure T))
    (hD2 : Integrable (fun s => diff s^2) (timeMeasure T)) :
    ∀ t∈Icc 0 T, u t^2≤3*(m^2+(T/4)*(∫ s,diff s^2 ∂timeMeasure T)+M^2) := by
  intro t ht
  have hCS := actual_time_drift_CS T t hT ht diff hD hD2
  have hM : 0≤M := (abs_nonneg _).trans (hDoob t ht)
  have hM2 := (sq_le_sq₀ (abs_nonneg _) hM).2 (hDoob t ht)
  rw [sq_abs] at hM2
  rw [hWeak t ht]
  let x := (1/2)*(∫ s in (0:ℝ)..t,diff s)
  have hu : (m+x+mart t)^2≤3*(m^2+x^2+mart t^2) := by
    nlinarith [sq_nonneg (m-x),sq_nonneg (x-mart t),sq_nonneg (m-mart t)]
  calc
    _ ≤ _ := hu
    _ ≤ _ := by
      have hh : x^2≤(T/4)*(∫ s,diff s^2 ∂timeMeasure T) := by
        dsimp [x]
        nlinarith
      linarith

#print axioms integrable_BDG_majorant
#print axioms scalar_path_square_envelope
end
end MuellerMartingale
