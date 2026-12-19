import NonMongeMain
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Comap
open MeasureTheory Set Metric
open scoped ENNReal
namespace NonMongeCoulomb

abbrev BaseBall (c : X) (r : ℝ) := ↥(ball c r)

noncomputable def baseVolume (c : X) (r : ℝ) : Measure (BaseBall c r) :=
  Measure.comap Subtype.val volume

noncomputable def bump (c : X) (r : ℝ) (x : BaseBall c r) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(r^2 - dist (x : X) c ^ 2)⁻¹))

theorem bump_measurable (c : X) (r : ℝ) : Measurable (bump c r) := by
  unfold bump
  fun_prop

theorem baseVolume_univ (c : X) (r : ℝ) :
    baseVolume c r univ = volume (ball c r) := by
  unfold baseVolume
  have hh : MeasurableEmbedding (Subtype.val : BaseBall c r → X) :=
    MeasurableEmbedding.subtype_coe measurableSet_ball
  rw [Measure.comap_apply _ hh.injective (fun _ hs => hh.measurableSet_image.mpr hs) _ MeasurableSet.univ,
    image_univ, Subtype.range_coe]

noncomputable def rawCentral (c : X) (r : ℝ) : Measure (BaseBall c r) :=
  (baseVolume c r).withDensity (bump c r)

noncomputable def central (c : X) (r : ℝ) : Measure (BaseBall c r) :=
  (rawCentral c r univ)⁻¹ • rawCentral c r

theorem rawCentral_mass (c : X) {r : ℝ} (hr : 0 < r) :
    rawCentral c r univ ≠ 0 ∧ rawCentral c r univ ≠ ∞ := by
  unfold rawCentral
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hn : baseVolume c r univ ≠ 0 := by
    rw [baseVolume_univ]; exact (measure_ball_pos volume c hr).ne'
  constructor
  · intro hz
    have hh := (lintegral_eq_zero_iff (bump_measurable c r)).1 hz
    letI : Filter.NeBot (ae (baseVolume c r)) := ae_neBot.2 fun h => hn (by simp [h])
    obtain ⟨x,hx⟩ := hh.exists
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hx
  · apply ne_of_lt
    apply lt_of_le_of_lt (b := baseVolume c r univ)
    · rw [← lintegral_one]
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_one.mpr
      apply Real.exp_le_one_iff.mpr
      apply neg_nonpos.mpr
      have hx : dist (x:X) c < r := x.property
      exact inv_nonneg.mpr (sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg hx.le _))
    · rw [baseVolume_univ]
      exact measure_ball_lt_top

theorem central_probability (c : X) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (central c r) := by
  constructor
  rw [central,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (rawCentral_mass c hr).1 (rawCentral_mass c hr).2

/-- Exact normalized smooth-bump law on the small central ball. This uses the actual
coercive Coulomb contact charts through its stated local geometry interface. -/
theorem bump_modified_data_no_monge (c : X) {r : ℝ} (hr : 0<r)
    (C : Charts (BaseBall c r)) (hcenter : C.site 0 = Subtype.val)
    (D : ContactData C (central c r)) :
    let ρ := target C (central c r)
    let γ₀ := optimalPlan C (central c r)
    feasible ρ γ₀ ∧ (∀ γ : Measure Config, feasible ρ γ → cost γ₀ ≤ cost γ) ∧
    (∀ γ : Measure Config, feasible ρ γ → cost γ = cost γ₀ → ∀ᵐ q ∂γ, contact C q) ∧
    ¬ ∃ T U : X → X, Measurable T ∧ Measurable U ∧
      feasible ρ (ρ.map (graph T U)) ∧ cost (ρ.map (graph T U)) = cost γ₀ := by
  letI := central_probability c hr
  exact modified_data_no_monge C (central c r) D

#print axioms central_probability
#print axioms bump_modified_data_no_monge
end NonMongeCoulomb
