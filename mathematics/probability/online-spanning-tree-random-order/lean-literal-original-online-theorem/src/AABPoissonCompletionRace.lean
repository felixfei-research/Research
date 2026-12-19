import AABRepairOnlineEnclosure
import Mathlib.Probability.Distributions.Exponential
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
set_option maxHeartbeats 1000000

theorem expMeasure_eq_weighted_volume (r : ℝ) :
    expMeasure r = volume.withDensity (exponentialPDF r) := rfl

theorem exponentialPDF_meas (r : ℝ) : Measurable (exponentialPDF r) :=
  ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal _)

theorem expMeasure_pos_gap (r : ℝ) :
    ∀ᵐ x ∂expMeasure r, 0<x := by
  rw [expMeasure_eq_weighted_volume]
  apply ae_iff.mpr
  have hJ : {x : ℝ | ¬0<x} = Set.Iic 0 := by ext x; simp
  rw [hJ,withDensity_apply _ measurableSet_Iic]
  apply (lintegral_eq_zero_iff' (exponentialPDF_meas r).aemeasurable).mpr
  have hzero : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Set.Iic 0), x ≠ 0 := by
    have h : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
      apply ae_iff.mpr
      simpa using (measure_singleton (μ:=(volume : Measure ℝ)) (0:ℝ))
    exact ae_mono Measure.restrict_le_self h
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Iic,hzero] with x hx hx0
  exact exponentialPDF_of_neg (lt_of_le_of_ne hx hx0)

theorem expDensity_tilt_eq {r : ℝ} (hr : 1<r) (x : ℝ) :
    (exponentialPDF r x).toReal • Real.exp x =
      (exponentialPDF (r-1) x).toReal • (r/(r-1)) := by
  have hp : 0 < r-1 := sub_pos.mpr hr
  have hr0 : 0<r := zero_lt_one.trans hr
  by_cases hx : 0≤x
  · rw [exponentialPDF_of_nonneg hx,exponentialPDF_of_nonneg hx,
      ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity),smul_eq_mul,smul_eq_mul]
    have hx_exp : Real.exp (-(r*x)) * Real.exp x = Real.exp (-((r-1)*x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [mul_assoc,hx_exp]
    field_simp [hp.ne']
    <;> ring
  · simp [exponentialPDF_of_neg (lt_of_not_ge hx)]

theorem expMeasure_exp_integrable {r : ℝ} (hr : 1<r) :
    Integrable Real.exp (expMeasure r) := by
  have hp : 0 < r-1 := sub_pos.mpr hr
  haveI : IsProbabilityMeasure (expMeasure (r-1)) := isProbabilityMeasure_expMeasure hp
  have HI : Integrable (fun _ : ℝ => (r/(r-1))) (expMeasure (r-1)) := integrable_const _
  rw [expMeasure_eq_weighted_volume] at HI ⊢
  have hfin (a : ℝ) : ∀ᵐ x ∂(volume:Measure ℝ), exponentialPDF a x < ⊤ :=
    ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  rw [integrable_withDensity_iff_integrable_smul' (exponentialPDF_meas _) (hfin _)] at HI ⊢
  exact HI.congr (ae_of_all _ (fun x => (expDensity_tilt_eq hr x).symm))

theorem expMeasure_exp_moment {r : ℝ} (hr : 1<r) :
    (∫ x, Real.exp x ∂expMeasure r) = r/(r-1) := by
  have hp : 0 < r-1 := sub_pos.mpr hr
  haveI : IsProbabilityMeasure (expMeasure (r-1)) := isProbabilityMeasure_expMeasure hp
  have hf (a : ℝ) : ∀ᵐ x ∂(volume:Measure ℝ), exponentialPDF a x < ⊤ :=
    ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  calc
    _ = ∫ x, (exponentialPDF r x).toReal • Real.exp x := by
      rw [expMeasure_eq_weighted_volume,integral_withDensity_eq_integral_toReal_smul (exponentialPDF_meas r) (hf r)]
    _ = ∫ x, (exponentialPDF (r-1) x).toReal • (r/(r-1)) :=
      integral_congr_ae (ae_of_all _ (expDensity_tilt_eq hr))
    _ = ∫ _ : ℝ, r/(r-1) ∂expMeasure (r-1) := by
      rw [expMeasure_eq_weighted_volume,integral_withDensity_eq_integral_toReal_smul (exponentialPDF_meas _) (hf _)]
    _ = _ := by simp

#print axioms expMeasure_exp_moment

theorem expMeasure_survival {r : ℝ} (hr : 0<r) (s : ℝ) :
    expMeasure r (Set.Ioi s) =
      ENNReal.ofReal (if 0≤s then Real.exp (-(r*s)) else 1) := by
  letI := isProbabilityMeasure_expMeasure hr
  have h := measureReal_compl (μ:=expMeasure r) (s:=Set.Iic s) measurableSet_Iic
  have h1 : (expMeasure r).real Set.univ = 1 := by simp [Measure.real]
  rw [compl_Iic,h1,← cdf_eq_real,cdf_expMeasure_eq hr] at h
  have he : (expMeasure r).real (Set.Ioi s) = if 0≤s then Real.exp (-(r*s)) else 1 := by
    by_cases hs : 0≤s <;> simp [hs] at h ⊢ <;> linarith
  rw [← he,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]

def finiteExponentialRace {I : Type*} [Fintype I] [Nonempty I] (x : I → ℝ) : ℝ :=
  (Finset.univ : Finset I).inf' Finset.univ_nonempty x

theorem finiteExponentialRace_Ioi {I : Type*} [Fintype I] [Nonempty I] (s : ℝ) :
    finiteExponentialRace (I:=I) ⁻¹' Set.Ioi s = Set.univ.pi (fun _ : I => Set.Ioi s) := by
  ext x
  simp [finiteExponentialRace,Finset.lt_inf'_iff,Set.mem_univ_pi]

theorem finiteExponentialRace_meas {I : Type*} [Fintype I] [Nonempty I] :
    Measurable (finiteExponentialRace (I:=I)) := by
  apply measurable_of_Ioi
  intro s
  rw [finiteExponentialRace_Ioi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ioi

theorem finiteExponentialRace_law {I : Type*} [Fintype I] [Nonempty I] {r : ℝ} (hr : 0<r) :
    (Measure.pi (fun _ : I => expMeasure r)).map finiteExponentialRace =
      expMeasure (r*Fintype.card I) := by
  letI := isProbabilityMeasure_expMeasure hr
  have hp : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  letI := isProbabilityMeasure_expMeasure (mul_pos hr hp)
  let μ := (Measure.pi (fun _ : I => expMeasure r)).map finiteExponentialRace
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map finiteExponentialRace_meas.aemeasurable
  have H (s : ℝ) : μ (Set.Ioi s) = expMeasure (r*Fintype.card I) (Set.Ioi s) := by
    rw [show μ = (Measure.pi (fun _ : I => expMeasure r)).map finiteExponentialRace from rfl,
      Measure.map_apply finiteExponentialRace_meas measurableSet_Ioi,finiteExponentialRace_Ioi,
      Measure.pi_pi,Finset.prod_const,Finset.card_univ,expMeasure_survival hr,
      expMeasure_survival (mul_pos hr hp)]
    by_cases hs : 0≤s
    · rw [if_pos hs,if_pos hs,← ENNReal.ofReal_pow (Real.exp_pos _).le,← Real.exp_nat_mul]
      congr 2
      ring
    · simp [hs]
  apply Measure.ext_of_Iic
  intro s
  apply ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
  have hμ := measureReal_compl (μ:=μ) (s:=Set.Iic s) measurableSet_Iic
  have hν := measureReal_compl (μ:=expMeasure (r*Fintype.card I)) (s:=Set.Iic s) measurableSet_Iic
  have hμ1 : μ.real Set.univ = 1 := by simp [Measure.real]
  have hν1 : (expMeasure (r*Fintype.card I)).real Set.univ = 1 := by simp [Measure.real]
  rw [compl_Iic,hμ1] at hμ
  rw [compl_Iic,hν1] at hν
  change μ.real (Set.Iic s) = (expMeasure (r*Fintype.card I)).real (Set.Iic s)
  have h0 : μ.real (Set.Ioi s) = (expMeasure (r*Fintype.card I)).real (Set.Ioi s) := congrArg ENNReal.toReal (H s)
  linarith

#print axioms finiteExponentialRace_law
