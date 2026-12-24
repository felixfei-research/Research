import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Deterministic Hausdorff diameter-measure lower bound used in the
critical isotropic fractional Brownian range proof. Only the exact
diameter-cover normalization is used (`Measure.mkMetric`). The pointwise
occupation density input is a hypothesis, not a claimed stochastic result.
This tranche states the two elementary analytic gauge inputs explicitly. -/

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace CriticalRange

noncomputable section

/-- The literal near-zero gauge-carrying function on the positive real
axis. `Real.log` at zero uses Mathlib's total real logarithm. -/
def criticalGaugeReal (d : ℕ) (r : ℝ) : ℝ :=
  r^d * Real.log (1/r) * Real.log (Real.log (Real.log (1/r)))

/-- ENNReal extension. Positive finite diameter uses the exact formula,
not a ball-cover convention or a different logarithmic multiplier. -/
def criticalDiameterGauge (d : ℕ) (r : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (criticalGaugeReal d r.toReal)

@[simp] theorem criticalDiameterGauge_zero (d : ℕ) : criticalDiameterGauge d 0 = 0 := by
  simp [criticalDiameterGauge,criticalGaugeReal]

/-- Hausdorff measure charging diameters by the literal critical gauge. -/
def criticalDiameterMeasure {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (d : ℕ) : Measure X :=
  Measure.mkMetric (criticalDiameterGauge d)

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Vanishing positive-radius gauge and actual local density together
exclude any atom *at such a point*. No diffuse occupation premise. -/
theorem atom_zero_from_vanishing_ball_gauge (μ : Measure X) (g : ℝ≥0∞ → ℝ≥0∞)
    {C R : ℝ≥0∞} (hC : C ≠ ∞) (hR : 0 < R)
    (hzero : Tendsto g (𝓝[>] (0:ℝ≥0∞)) (𝓝 0))
    (x : X) (hball : ∀ r, 0 < r → r < R → μ (EMetric.ball x r) ≤ C*g r) :
    μ {x} = 0 := by
  haveI : NeBot (𝓝[>] (0 : ℝ≥0∞)) := nhdsGT_neBot_of_exists_gt ⟨R,hR⟩
  have hp : ∀ᶠ r in 𝓝[>] (0:ℝ≥0∞), 0 < r := self_mem_nhdsWithin
  have hm : ∀ᶠ r in 𝓝[>] (0:ℝ≥0∞), r < R :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hR)
  have hlim : Tendsto (fun r => C*g r) (𝓝[>] (0:ℝ≥0∞)) (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := C) hzero (Or.inr hC)
  have hle : ∀ᶠ r in 𝓝[>] (0:ℝ≥0∞), μ {x} ≤ C*g r := by
    filter_upwards [hp,hm] with r hr hlt
    have hsub : ({x} : Set X) ⊆ EMetric.ball x r := by
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact EMetric.mem_ball_self hr
    exact (measure_mono hsub).trans (hball r hr hlt)
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto hlim hle)

/-- Deterministic bridge: the dose of mass on E, scaled by
the two explicit constants, is dominated as a *measure* by the diameter
construction. Cover members need not be Borel: `Measure.restrict_apply'`
uses only measurability of E. A zero-diameter cover member meeting E is
proved null by the preceding local atom conclusion. -/
theorem restricted_mass_le_diameter_measure
    (μ : Measure X) (g : ℝ≥0∞ → ℝ≥0∞) (E : Set X) (hE : MeasurableSet E)
    {C D δ R : ℝ≥0∞} (hC₀ : C ≠ 0) (hC : C ≠ ∞) (hD₀ : D ≠ 0) (hD : D ≠ ∞)
    (hδ : 0 < δ) (hsmall : δ+δ < R)
    (hzero : Tendsto g (𝓝[>] (0:ℝ≥0∞)) (𝓝 0))
    (hdouble : ∀ r, 0 < r → r ≤ δ → g (r+r) ≤ D*g r)
    (hlocal : ∀ x ∈ E, ∀ r, 0 < r → r < R → μ (EMetric.ball x r) ≤ C*g r) :
    ((C*D)⁻¹ • μ.restrict E) ≤ Measure.mkMetric g := by
  have hR : 0 < R := (zero_le (δ+δ)).trans_lt hsmall
  have hM₀ : C*D ≠ 0 := mul_ne_zero hC₀ hD₀
  have hM : C*D ≠ ∞ := ENNReal.mul_ne_top hC hD
  apply Measure.le_mkMetric g ((C*D)⁻¹ • μ.restrict E) δ hδ
  intro U hUd
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply' hE]
  have hloc_bound : μ (U∩E) ≤ (C*D)*g (EMetric.diam U) := by
    by_cases hn : (U∩E).Nonempty
    · obtain ⟨x,hx⟩ := hn
      let r := EMetric.diam U
      change μ (U∩E) ≤ (C*D)*g r
      by_cases hr₀ : r = 0
      · have hU : U.Subsingleton := EMetric.diam_eq_zero_iff.mp hr₀
        have hsub : U∩E ⊆ {x} := by
          intro y hy
          exact Set.mem_singleton_iff.mpr (hU hy.1 hx.1)
        have hAtom := atom_zero_from_vanishing_ball_gauge μ g hC hR hzero x (hlocal x hx.2)
        calc
          _ ≤ μ {x} := measure_mono hsub
          _ = 0 := hAtom
          _ ≤ _ := zero_le _
      · have hrpos : 0 < r := pos_iff_ne_zero.mpr hr₀
        have hrle : r ≤ r+r := by simpa only [add_zero] using add_le_add_left (zero_le r) r
        have hrR : r+r < R := (add_le_add hUd hUd).trans_lt hsmall
        have hrfinite : r ≠ ∞ := ne_top_of_lt (hrle.trans_lt hrR)
        have hr2pos : 0 < r+r := hrpos.trans_le hrle
        have hSub : U∩E ⊆ EMetric.ball x (r+r) := by
          intro y hy
          exact (EMetric.edist_le_diam_of_mem hy.1 hx.1).trans_lt (ENNReal.lt_add_right hrfinite hr₀)
        calc
          _ ≤ μ (EMetric.ball x (r+r)) := measure_mono hSub
          _ ≤ C*g (r+r) := hlocal x hx.2 (r+r) hr2pos hrR
          _ ≤ C*(D*g r) := mul_le_mul_left' (hdouble r hrpos hUd) C
          _ = _ := (mul_assoc _ _ _).symm
    · have he : U∩E=∅ := Set.not_nonempty_iff_eq_empty.mp hn
      rw [he,measure_empty]
      exact zero_le _
  calc
    _ ≤ (C*D)⁻¹*((C*D)*g (EMetric.diam U)) := mul_le_mul_left' hloc_bound ((C*D)⁻¹)
    _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hM₀ hM,one_mul]

/-- The actual critical diameter measure of any set containing a
measurable localized occupation subset is quantitatively bounded below.
No assumptions on measurability of the enclosing image K are needed. -/
theorem literal_critical_range_diameter_lower
    (μ : Measure X) (d : ℕ) (E K : Set X) (hE : MeasurableSet E) (hEK : E ⊆ K)
    {C D δ R : ℝ≥0∞} (hC₀ : C ≠ 0) (hC : C ≠ ∞) (hD₀ : D ≠ 0) (hD : D ≠ ∞)
    (hδ : 0 < δ) (hsmall : δ+δ < R)
    (hzero : Tendsto (criticalDiameterGauge d) (𝓝[>] (0:ℝ≥0∞)) (𝓝 0))
    (hdouble : ∀ r, 0 < r → r ≤ δ → criticalDiameterGauge d (r+r) ≤ D*criticalDiameterGauge d r)
    (hlocal : ∀ x ∈ E, ∀ r, 0 < r → r < R →
      μ (EMetric.ball x r) ≤ C*criticalDiameterGauge d r) :
    (C*D)⁻¹ * μ E ≤ criticalDiameterMeasure d K := by
  have hdom := restricted_mass_le_diameter_measure μ (criticalDiameterGauge d) E hE
    hC₀ hC hD₀ hD hδ hsmall hzero hdouble hlocal
  have h := (Measure.le_iff'.mp hdom) K
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_superset hEK] at h
  exact h

end

end CriticalRange
