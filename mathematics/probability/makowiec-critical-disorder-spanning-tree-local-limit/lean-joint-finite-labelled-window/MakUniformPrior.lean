import MakLiteralCost
import Mathlib.Probability.Distributions.Exponential
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace MakWindow

noncomputable def exponentialToUniform (n x : ℝ) := n*(1-Real.exp (-x/n))

theorem exponentialToUniform_measurable (n : ℝ) : Measurable (exponentialToUniform n) := by
  unfold exponentialToUniform
  fun_prop

theorem scaledUniform_probability {n : ℝ} (hn : 0<n) : IsProbabilityMeasure (scaledUniform n) where
  measure_univ := by
    simp [scaledUniform,Real.volume_Ioc, ENNReal.ofReal_mul, hn.le, hn.ne',div_eq_mul_inv,
      ← ENNReal.ofReal_mul]

theorem exponential_scaled_interval {n y : ℝ} (hn : 0<n) (hy : 0≤y) (hyn : y<n) :
    (exponentialToUniform n) ⁻¹' Iic y = Iic (-(n*Real.log (1-y/n))) := by
  have hpos : 0 < 1-y/n := sub_pos.mpr ((div_lt_iff₀ hn).mpr (by simpa using hyn))
  ext x
  simp only [mem_preimage,mem_Iic,exponentialToUniform]
  have hEq : 1-y/n ≤ Real.exp (-x/n) ↔ x ≤ -(n * Real.log (1-y/n)) := by
    have he : 1-y/n = Real.exp (Real.log (1-y/n)) := (Real.exp_log hpos).symm
    conv_lhs => lhs; rw [he]
    rw [Real.exp_le_exp]
    constructor
    · intro h
      have hh := (le_div_iff₀ hn).mp h
      linarith
    · intro h
      apply (le_div_iff₀ hn).mpr
      linarith
  rw [← hEq]
  constructor
  · intro h
    have hh := (le_div_iff₀ hn).mpr (by simpa [mul_comm] using h)
    linarith
  · intro h
    have hh : 1-Real.exp (-x/n) ≤ y/n := by linarith
    simpa [mul_comm] using (le_div_iff₀ hn).mp hh

theorem scaledUniform_Iic_of_inside {n y : ℝ} (hn : 0<n) (hy : 0≤y) (hyn : y≤n) :
    (scaledUniform n).real (Iic y) = y/n := by
  unfold scaledUniform Measure.real
  rw [Measure.smul_apply,Measure.restrict_apply measurableSet_Iic]
  have he : Iic y ∩ Ioc (0:ℝ) n = Ioc 0 y := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Ioc]
    exact ⟨fun hx => ⟨hx.2.1,hx.1⟩, fun hx => ⟨hx.2,hx.1,hx.2.trans hyn⟩⟩
  rw [he,Real.volume_Ioc,sub_zero,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0≤1/n), ENNReal.toReal_ofReal hy]
  simp [div_eq_mul_inv,mul_comm]

theorem exponential_uniform_cdf_inside {n y : ℝ} (hn : 0<n) (hy : 0≤y) (hyn : y<n) :
    cdf (Measure.map (exponentialToUniform n) (expMeasure (1/n))) y =
      cdf (scaledUniform n) y := by
  letI := isProbabilityMeasure_expMeasure (by positivity : 0<1/n)
  letI := Measure.isProbabilityMeasure_map (exponentialToUniform_measurable n).aemeasurable
    (μ := expMeasure (1/n))
  letI := scaledUniform_probability hn
  rw [cdf_eq_real, cdf_eq_real, scaledUniform_Iic_of_inside hn hy hyn.le]
  unfold Measure.real
  rw [Measure.map_apply (exponentialToUniform_measurable n) measurableSet_Iic,
    exponential_scaled_interval hn hy hyn]
  change (expMeasure (1/n)).real (Iic (-(n * Real.log (1-y/n)))) = y/n
  rw [← cdf_eq_real,
    cdf_expMeasure_eq (by positivity : 0<1/n)]
  have hp : 0 < 1-y/n := sub_pos.mpr ((div_lt_iff₀ hn).mpr (by simpa using hyn))
  have hl : 0 ≤ -(n * Real.log (1-y/n)) := by
    have hlog : Real.log (1-y/n) ≤ 0 := Real.log_nonpos hp.le (by linarith [div_nonneg hy hn.le])
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hn.le hlog)
  rw [if_pos hl]
  have harg : -(1 / n * -(n * Real.log (1 - y / n))) = Real.log (1-y/n) := by
    field_simp
  rw [harg,Real.exp_log hp]
  ring

/-- Uniform marks in the original complete graph are the exact monotone
rescaling of mean-n exponential marks in Aldous–Steele's independent
unmarked local-limit theorem (not of its weighted tree law). -/
theorem exponential_map_scaledUniform {n : ℝ} (hn : 0<n) :
    Measure.map (exponentialToUniform n) (expMeasure (1/n)) = scaledUniform n := by
  letI := isProbabilityMeasure_expMeasure (by positivity : 0<1/n)
  letI := Measure.isProbabilityMeasure_map (exponentialToUniform_measurable n).aemeasurable
    (μ := expMeasure (1/n))
  letI := scaledUniform_probability hn
  apply Measure.eq_of_cdf
  ext y
  by_cases hy : 0≤y
  · by_cases h : y<n
    · exact exponential_uniform_cdf_inside hn hy h
    · have hn' := le_of_not_gt h
      rw [cdf_eq_real,cdf_eq_real]
      have hset : Iic y ∩ Ioc (0:ℝ) n = Ioc 0 n := by
        ext x
        simp only [mem_inter_iff,mem_Iic,mem_Ioc]
        exact ⟨And.right, fun hx => ⟨hx.2.trans hn',hx⟩⟩
      have hpre : exponentialToUniform n ⁻¹' Iic y = univ := by
        ext x
        simp only [mem_preimage,mem_Iic,mem_univ,iff_true,exponentialToUniform]
        have h := Real.exp_pos (-x/n)
        exact (mul_le_of_le_one_right hn.le (by linarith)).trans hn'
      unfold Measure.real scaledUniform
      rw [Measure.map_apply (exponentialToUniform_measurable n) measurableSet_Iic,hpre,
        measure_univ, Measure.smul_apply,Measure.restrict_apply measurableSet_Iic,hset]
      have he : ENNReal.ofReal (1/n) • volume (Ioc (0:ℝ) n) = 1 := by
        have hh := (scaledUniform_probability hn).measure_univ
        simpa [scaledUniform] using hh
      rw [he]
  · rw [cdf_eq_real,cdf_eq_real]
    unfold Measure.real scaledUniform
    have hset : Iic y ∩ Ioc (0:ℝ) n = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x h
      exact hy (h.2.1.le.trans h.1)
    have hsub : exponentialToUniform n ⁻¹' Iic y ⊆ Iic (0:ℝ) := by
      intro x hx
      by_contra hh
      have h' : 0<x := lt_of_not_ge hh
      have hx' : n*(1-Real.exp (-x/n)) ≤ y := hx
      have hExp : Real.exp (-x/n) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h'.le) hn.le)
      exact hy ((mul_nonneg hn.le (sub_nonneg.mpr hExp)).trans hx')
    have hzero : (expMeasure (1/n)) (Iic (0:ℝ)) = 0 := by
      have hh := cdf_expMeasure_eq (r := 1/n) (by positivity : 0<1/n) (0:ℝ)
      rw [cdf_eq_real] at hh
      have hR : (expMeasure (1/n)).real (Iic (0:ℝ))=0 := by simpa using hh
      exact ((ENNReal.toReal_eq_zero_iff _).mp hR).resolve_right (measure_ne_top _ _)
    rw [Measure.map_apply (exponentialToUniform_measurable n) measurableSet_Iic,
      show (expMeasure (1/n)) (exponentialToUniform n ⁻¹' Iic y) = 0 from
        measure_mono_null hsub hzero,
      Measure.smul_apply,Measure.restrict_apply measurableSet_Iic,hset]
    simp

end MakWindow
