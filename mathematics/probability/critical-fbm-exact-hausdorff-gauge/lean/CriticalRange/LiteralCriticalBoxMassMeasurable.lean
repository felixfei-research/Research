import CriticalRange.ActualContinuousPathBorel
import CriticalRange.ActualDiameterOpenCoverContent
import CriticalRange.ActualSparseRationalCutoff
import CriticalRange.CriticalDyadicRows
import CriticalRange.ActualUniformBallSmoothing
import Mathlib.Topology.Order.LeftRight

/-! Measurability of the literal critical diameter mass of the actual
compact-parameter range. The gauge-continuity and open-cover identities
below are proved, not assumed. The exceptional noncontinuous paths
are replaced only for the continuous-map-valued measurable version.
This is source only, not yet compiled. -/

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace CriticalRange
noncomputable section

theorem literal_critical_diameter_gauge_continuous_small (d : ℕ) (hd : 0<d)
    {r : ℝ≥0∞} (hsmall : r < ENNReal.ofReal criticalLogRadius) :
    ContinuousAt (criticalDiameterGauge d) r := by
  by_cases hz : r = 0
  · subst r
    have hRight : ContinuousWithinAt (criticalDiameterGauge d) (Ioi 0) 0 := by
      simpa only [ContinuousWithinAt,criticalDiameterGauge_zero] using
        (criticalDiameterGauge_tendsto_zero hd)
    have hIci : Ici (0:ℝ≥0∞) = univ := by ext t; simp
    simpa only [hIci,continuousWithinAt_univ] using
      (continuousWithinAt_Ioi_iff_Ici.mp hRight)
  · have htop : r ≠ ∞ := ne_top_of_lt (hsmall.trans_le le_top)
    have hr : 0<r.toReal := ENNReal.toReal_pos hz htop
    have hR : r.toReal < criticalLogRadius := by
      have h := (ENNReal.toReal_lt_toReal htop ENNReal.ofReal_ne_top).2 hsmall
      rwa [ENNReal.toReal_ofReal criticalLogRadius_pos.le] at h
    have hLogInner : Real.exp 1 < Real.log (1/r.toReal) := by
      have h := Real.log_lt_log hr hR
      change Real.log r.toReal < Real.log (Real.exp (-Real.exp 1)) at h
      rw [Real.log_exp] at h
      rw [one_div,Real.log_inv]
      linarith only [h]
    have hL₁ : 0<Real.log (1/r.toReal) := (Real.exp_pos _).trans hLogInner
    have hL₂ : 0<Real.log (Real.log (1/r.toReal)) := by
      have h := Real.log_lt_log (Real.exp_pos 1) hLogInner
      rw [Real.log_exp] at h
      exact zero_lt_one.trans h
    have hInv : ContinuousAt (fun s : ℝ => 1/s) r.toReal :=
      continuousAt_const.div continuousAt_id hr.ne'
    have hLog : ContinuousAt (fun s : ℝ => Real.log (1/s)) r.toReal :=
      hInv.log ((one_div_pos.mpr hr).ne')
    have hLogLog := hLog.log hL₁.ne'
    have hTriple := hLogLog.log hL₂.ne'
    have hpow : ContinuousAt (fun s : ℝ => s^d) r.toReal := continuousAt_id.pow d
    have hG : ContinuousAt (criticalGaugeReal d) r.toReal :=
      (hpow.mul hLog).mul hTriple
    exact ENNReal.continuous_ofReal.continuousAt.comp
      (hG.comp (ENNReal.continuousAt_toReal htop))

def literalCriticalBoxCostRadius (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (criticalSparseRadius n)

theorem literal_critical_box_cost_radius_pos (n : ℕ) :
    0<literalCriticalBoxCostRadius n := ENNReal.ofReal_pos.mpr (critical_sparse_radius_pos n)

theorem literal_critical_box_cost_radius_lt_small (n : ℕ) :
    literalCriticalBoxCostRadius n < ENNReal.ofReal criticalLogRadius := by
  unfold literalCriticalBoxCostRadius
  apply (ENNReal.ofReal_lt_ofReal_iff criticalLogRadius_pos).2
  unfold criticalSparseRadius criticalLogRadius
  apply Real.exp_lt_exp.mpr
  apply neg_lt_neg
  exact Real.exp_lt_exp.mpr (by linarith only [show 0≤(n:ℝ) from Nat.cast_nonneg n])

theorem literal_critical_box_cost_radius_tendsto_zero :
    Tendsto literalCriticalBoxCostRadius atTop (𝓝 0) := by
  simpa only [literalCriticalBoxCostRadius, Function.comp_def, ENNReal.ofReal_zero] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp critical_sparse_radius_tendsto_zero

theorem literal_critical_range_mass_eq_open_costs {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (d : ℕ) (hd : 0<d) (K : Set X) :
    criticalDiameterMeasure d K =
      ⨆ n, actualOpenDiameterCutoff (criticalDiameterGauge d) K (literalCriticalBoxCostRadius n) := by
  apply actual_metric_measure_eq_iSup_open_cutoffs (criticalDiameterGauge d) K _
    (ENNReal.ofReal criticalLogRadius) literal_critical_box_cost_radius_pos
    literal_critical_box_cost_radius_lt_small
  · intro δ hδ
    obtain ⟨n,hn⟩ := (literal_critical_box_cost_radius_tendsto_zero.eventually
      (Iio_mem_nhds hδ)).exists
    exact ⟨n,hn.le⟩
  · exact fun _ hr => literal_critical_diameter_gauge_continuous_small d hd hr
  · exact fun _ _ => ENNReal.ofReal_ne_top

/-- Borel measurability of the literal critical Hausdorff mass on the
continuous compact-domain path space, with no supplied mass-functional
measurability. -/
theorem measurable_literal_critical_range_mass_on_paths {T X : Type*}
    [TopologicalSpace T] [CompactSpace T] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace C(T, X)] [BorelSpace C(T, X)] (d : ℕ) (hd : 0<d) :
    Measurable (fun f : C(T, X) => criticalDiameterMeasure d (range f)) := by
  simp_rw [literal_critical_range_mass_eq_open_costs d hd]
  exact Measurable.iSup fun n =>
    measurable_actual_open_cost_on_continuous_paths _ (literalCriticalBoxCostRadius n)

/-- The actual original-process box mass is a.e. measurable as soon as
the jointly measurable field has a.s. continuous sample paths. The
covariance law and the critical stochastic moment argument are not
needed for this measurability claim. -/
theorem aemeasurable_literal_compact_range_mass {Ω : Type*} [MeasurableSpace Ω]
    {d N : ℕ} (hd : 0<d) (P : Measure Ω)
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (J : Set (ParameterEuclidean N)) (hJ : IsCompact J)
    (hcts : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t))) :
    AEMeasurable (fun ω => criticalDiameterMeasure d ((fun t => x (ω,t)) '' J)) P := by
  letI : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  letI : MeasurableSpace C(J, CriticalSpatial d) := borel _
  letI : BorelSpace C(J, CriticalSpatial d) := ⟨rfl⟩
  let fall : C(J, CriticalSpatial d) := ContinuousMap.const J 0
  let F : Ω → C(J, CriticalSpatial d) :=
    fun ω => ContinuousMap.mkD (fun t : J => x (ω,(t:ParameterEuclidean N))) fall
  have hSlice : ∀ᵐ ω ∂P, Continuous (fun t : J => x (ω,(t:ParameterEuclidean N))) :=
    hcts.mono fun ω hω => hω.comp continuous_subtype_val
  have hEval (t : J) : AEMeasurable (fun ω => x (ω,(t:ParameterEuclidean N))) P :=
    (hx.comp (measurable_id.prodMk measurable_const)).aemeasurable
  have hF : AEMeasurable F P :=
    aemeasurable_actual_continuous_path P _ fall hEval hSlice
  have hM := (measurable_literal_critical_range_mass_on_paths
    (T := J) (X := CriticalSpatial d) d hd).comp_aemeasurable hF
  apply hM.congr
  filter_upwards [hSlice] with ω hω
  have hRange : range (F ω : J → CriticalSpatial d) = (fun t => x (ω,t)) '' J := by
    ext y
    constructor
    · rintro ⟨t,ht⟩
      have he : F ω t = x (ω,(t:ParameterEuclidean N)) :=
        ContinuousMap.mkD_apply_of_continuous (g := fall) hω
      exact ⟨t,t.property,he.symm.trans ht⟩
    · rintro ⟨t,ht,hy⟩
      let u : J := ⟨t,ht⟩
      have he : F ω u = x (ω,(u:ParameterEuclidean N)) :=
        ContinuousMap.mkD_apply_of_continuous (g := fall) hω
      exact ⟨u,he.trans hy⟩
  change criticalDiameterMeasure d (range (F ω : J → CriticalSpatial d)) =
    criticalDiameterMeasure d ((fun t => x (ω,t)) '' J)
  rw [hRange]

end
end CriticalRange
