import ZwartPhysicalJoin
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
open MeasureTheory Set
open scoped ENNReal Interval
namespace ZwartEmpty

def serviceTriangle : Set (ℝ × ℝ) := {z | z.2 ∈ Icc 0 z.1}

theorem serviceTriangle_measurable : MeasurableSet serviceTriangle :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst)

noncomputable def residualBase (σ : Measure ℝ) : Measure ℝ :=
  (((σ.prod volume).restrict serviceTriangle).map Prod.snd)

/-- The equilibrium residual law is the residual coordinate of the
size-biased service interval, with the original service mean normalization. -/
noncomputable def stationaryResidual (σ : Measure ℝ) (m : ℝ) : Measure ℝ :=
  ENNReal.ofReal m⁻¹ • residualBase σ

theorem residualBase_mass (σ : Measure ℝ) [IsFiniteMeasure σ] :
    residualBase σ univ = ∫⁻ s, ENNReal.ofReal s ∂σ := by
  rw [residualBase, Measure.map_apply measurable_snd MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ, Measure.prod_apply serviceTriangle_measurable]
  apply lintegral_congr
  intro s
  change volume (Icc 0 s) = _
  simp [Real.volume_Icc]

theorem stationaryResidual_probability (σ : Measure ℝ) [IsFiniteMeasure σ]
    (hs : ∀ᵐ s ∂σ, 0 ≤ s) (hI : Integrable id σ) {m : ℝ}
    (hm : 0 < m) (hmean : (∫ s, s ∂σ) = m) :
    IsProbabilityMeasure (stationaryResidual σ m) := by
  refine ⟨?_⟩
  have hR : (∫⁻ s, ENNReal.ofReal s ∂σ) = ENNReal.ofReal m := by
    have h := ofReal_integral_eq_lintegral_ofReal hI hs
    change ENNReal.ofReal (∫ s, s ∂σ) = _ at h
    rw [hmean] at h
    exact h.symm
  rw [stationaryResidual, Measure.smul_apply, smul_eq_mul, residualBase_mass,
    hR, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ hm.ne', ENNReal.ofReal_one]

theorem integral_service_interval (s : ℝ) (hs : 0 ≤ s) :
    (∫ x in Icc 0 s, x) = s^2/2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs, integral_id]
  ring

theorem integrate_serviceTriangle (σ : Measure ℝ) [IsFiniteMeasure σ]
    (hs : ∀ᵐ s ∂σ, 0 ≤ s) (h2 : Integrable (fun s : ℝ => s^2) σ) :
    Integrable id (residualBase σ) ∧
    (∫ x, x ∂residualBase σ) = (∫ s, s^2 ∂σ)/2 := by
  let F : ℝ×ℝ → ℝ := serviceTriangle.indicator Prod.snd
  have hF : Measurable F := measurable_snd.indicator serviceTriangle_measurable
  have hr (s : ℝ) : (fun x => F (s,x)) = (Icc 0 s).indicator id := by
    funext x
    rfl
  have hpoint (s : ℝ) (h : 0 ≤ s) : (∫ x, F (s,x)) = s^2/2 := by
    rw [hr, integral_indicator measurableSet_Icc]
    exact integral_service_interval s h
  have hInt : Integrable F (σ.prod volume) := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).2
    constructor
    · apply ae_of_all
      intro s
      rw [hr, integrable_indicator_iff measurableSet_Icc]
      exact continuous_id.integrableOn_Icc
    · refine (h2.div_const 2).congr ?_
      filter_upwards [hs] with s hs'
      rw [← hpoint s hs']
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change F (s,x) = ‖F (s,x)‖
        rw [Real.norm_eq_abs, abs_of_nonneg]
        by_cases hx : (s,x) ∈ serviceTriangle
        · simpa [F, hx] using (Set.mem_Icc.mp hx).1
        · simp [F, hx]
  have hRestrict : Integrable Prod.snd ((σ.prod volume).restrict serviceTriangle) :=
    (integrable_indicator_iff serviceTriangle_measurable).mp hInt
  have hm : Integrable id (residualBase σ) := by
    unfold residualBase
    exact (integrable_map_measure measurable_id.aestronglyMeasurable
      measurable_snd.aemeasurable).2 hRestrict
  refine ⟨hm,?_⟩
  calc
    (∫ x, x ∂residualBase σ) = ∫ p in serviceTriangle, p.2 ∂σ.prod volume :=
      integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable
    _ = ∫ p, F p ∂σ.prod volume := (integral_indicator serviceTriangle_measurable).symm
    _ = ∫ s, s^2/2 ∂σ := by
      rw [integral_prod F hInt]
      apply integral_congr_ae
      exact hs.mono fun s h => hpoint s h
    _ = _ := integral_div _ _

theorem stationaryResidual_firstMoment (σ : Measure ℝ) [IsFiniteMeasure σ]
    (hs : ∀ᵐ s ∂σ, 0 ≤ s) (h2 : Integrable (fun s : ℝ => s^2) σ) {m : ℝ} (hm : 0<m) :
    Integrable id (stationaryResidual σ m) ∧
      (∫ x, x ∂stationaryResidual σ m) = (∫ s, s^2 ∂σ)/(2*m) := by
  obtain ⟨hI,hM⟩ := integrate_serviceTriangle σ hs h2
  refine ⟨hI.smul_measure ENNReal.ofReal_ne_top,?_⟩
  rw [stationaryResidual, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), hM,
    smul_eq_mul]
  ring
#print axioms stationaryResidual_firstMoment
#print axioms stationaryResidual_probability
end ZwartEmpty
