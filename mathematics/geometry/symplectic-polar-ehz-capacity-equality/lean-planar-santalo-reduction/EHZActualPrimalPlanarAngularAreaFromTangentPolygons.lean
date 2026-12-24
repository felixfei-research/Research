import EHZAngularMeshPrimalEnergyLimit
import EHZOrdinarySantaloFromPrimalArea
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace EHZQuarterTurn

/-- The actual tangent polygons converge in actual Lebesgue area to the
original compact convex body. This proof is by pointwise indicator
convergence on a single square, not by a formal support-to-volume claim. -/
theorem actualUniformTangentPolygon_area_tendsto_original
    (K : Set RealPlane) (hK : IsCompact K) (hKV : Convex ℝ K) (hne : K.Nonempty)
    (hPer : Function.Periodic (actualPlanarAngularSupport K) Real.pi)
    (hc : Continuous (actualPlanarAngularSupport K)) (R : ℝ)
    (hR : ∀ t, actualPlanarAngularSupport K t ≤ R) :
    Tendsto (fun n : ℕ => (volume : Measure RealPlane).real
      (actualUniformTangentPolygon K (n + 1))) atTop
      (𝓝 ((volume : Measure RealPlane).real K)) := by
  let B : Set RealPlane := Icc (-R) R ×ˢ Icc (-R) R
  let P : ℕ → Set RealPlane := fun n => actualUniformTangentPolygon K (n + 1)
  let F : ℕ → RealPlane → ℝ := fun n => (P n).indicator (fun _ => (1 : ℝ))
  let f : RealPlane → ℝ := K.indicator (fun _ => (1 : ℝ))
  let C : RealPlane → ℝ := B.indicator (fun _ => (1 : ℝ))
  have hBm : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hBC : IsCompact B := isCompact_Icc.prod isCompact_Icc
  letI : IsFiniteMeasure ((volume : Measure RealPlane).restrict B) :=
    isFiniteMeasure_restrict.mpr hBC.measure_lt_top.ne
  have hCi : Integrable C (volume : Measure RealPlane) :=
    (integrable_indicator_iff hBm).mpr (integrable_const (1 : ℝ))
  have hPm (n : ℕ) : MeasurableSet (P n) :=
    (actualUniformTangentPolygon_closed K (n + 1)).measurableSet
  have hFm (n : ℕ) : Measurable (F n) := measurable_const.indicator (hPm n)
  have hBound (n : ℕ) (p : RealPlane) : ‖F n p‖ ≤ C p := by
    by_cases hp : p ∈ P n
    · have hb : p ∈ B := actualUniformTangentPolygon_subset_square K (n + 1)
        (Nat.succ_pos n) R hR hp
      simp only [F, C, indicator_of_mem hp, indicator_of_mem hb, norm_one, le_rfl]
    · by_cases hb : p ∈ B
      · simp only [F, C, indicator_of_notMem hp, indicator_of_mem hb, norm_zero, zero_le_one]
      · simp only [F, C, indicator_of_notMem hp, indicator_of_notMem hb, norm_zero, le_rfl]
  have hpoint (p : RealPlane) : Tendsto (fun n => F n p) atTop (𝓝 (f p)) := by
    by_cases hpK : p ∈ K
    · refine tendsto_const_nhds.congr' (Eventually.of_forall (fun n => ?_))
      have hpP : p ∈ P n := subset_actualUniformTangentPolygon K hK hne _ hpK
      simp only [F, f, indicator_of_mem hpK, indicator_of_mem hpP]
    · have hn : ¬ ∀ t, angularDot t p ≤ actualPlanarAngularSupport K t :=
        fun h => hpK ((mem_planar_iff_angularSupport K hK hKV hne p).mpr h)
      obtain ⟨t, ht⟩ := not_forall.mp hn
      let J : ℝ → ℝ := fun s => angularDot s p - actualPlanarAngularSupport K s
      have hJ : Continuous J :=
        ((continuous_const.mul Real.continuous_cos).add
          (continuous_const.mul Real.continuous_sin)).sub hc
      have hJ0 : 0 < J t := sub_pos.mpr (lt_of_not_ge ht)
      have hevt : ∀ᶠ n in atTop, 0 < J (ehzAngularCellLeft (n + 1) t) :=
        ((hJ.continuousAt.tendsto).comp (ehzAngularCell_edges_tendsto t).1).eventually
          (Ioi_mem_nhds hJ0)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hevt] with n hn'
      have hpP : p ∉ P n := by
        intro hpp
        have h := (actualUniformTangentPolygon_mem_integer_iff K (Nat.succ_pos n) hPer p).mp
          hpp (ehzAngularCellIndex (n + 1) t)
        exact (not_lt_of_ge (sub_nonpos.mpr h)) hn'
      simp only [f, F, indicator_of_notMem hpK, indicator_of_notMem hpP]
  have hconv : Tendsto (fun n : ℕ => ∫ p, F n p) atTop (𝓝 (∫ p, f p)) :=
    tendsto_integral_filter_of_dominated_convergence C
      (Eventually.of_forall (fun n => (hFm n).aestronglyMeasurable))
      (Eventually.of_forall (fun n => Eventually.of_forall (hBound n)))
      hCi (Eventually.of_forall hpoint)
  have hFn (n : ℕ) : (∫ p, F n p) = (volume : Measure RealPlane).real (P n) := by
    dsimp only [F]
    rw [integral_indicator (hPm n), setIntegral_const, smul_eq_mul, mul_one]
  have hfk : (∫ p, f p) = (volume : Measure RealPlane).real K := by
    dsimp only [f]
    rw [integral_indicator hK.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
  simpa only [hFn, hfk, P] using hconv

/-- Actual nonsmooth primal support-area formula for the original symmetric
convex body. The two competing limits are of precisely the same genuine
finite tangent polygons. The derivative in the conclusion is the ordinary
real derivative of the original support. -/
theorem primal_planar_angular_area_formula :
    PrimalPlanarAngularAreaFormula := by
  intro K hK hKV hSym h0
  let h := actualPlanarAngularSupport K
  let g := deriv h
  have hne : K.Nonempty := ⟨0, interior_subset h0⟩
  obtain ⟨L, m, R, hm, hlow, hR, hLip, hPer, hgm, hgb, hdae⟩ :=
    actual_planar_support_nonsmooth_data K hK hSym h0
  have hPos (t : ℝ) : 0 < h t := hm.trans_le (hlow t)
  have hAbs (t : ℝ) : |h t| ≤ R := by
    rw [abs_of_pos (hPos t)]
    exact hR t
  have hGeom := actualUniformTangentPolygon_area_tendsto_original K hK hKV hne
    hPer hLip.continuous R hR
  obtain ⟨hLimH, hLimG⟩ := ehzAngularMesh_square_energies_tendsto h g L R hLip hAbs hdae
  let defn : ℕ → ℝ := fun n =>
    let d := ehzAngularStep (n + 1)
    (1 - Real.cos d) / (d * Real.sin d) *
      (∫ t in (0 : ℝ)..(2 * Real.pi), ehzAngularMeshHeight h (n + 1) t ^ 2) -
    d / (2 * Real.sin d) *
      (∫ t in (0 : ℝ)..(2 * Real.pi), ehzAngularMeshSlope h (n + 1) t ^ 2)
  have hAnalytic : Tendsto defn atTop
      (𝓝 ((1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(2 * Real.pi), h t ^ 2) -
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(2 * Real.pi), g t ^ 2))) :=
    (ehzAngular_area_factor_tendsto.mul hLimH).sub
      (ehzAngular_slope_factor_tendsto.mul hLimG)
  have hEq (n : ℕ) : defn n = (volume : Measure RealPlane).real
      (actualUniformTangentPolygon K (n + 1)) :=
    (actualUniformTangentPolygon_real_area_integrals K hK hne (n + 1)
      (Nat.succ_pos n) hPer hPos).symm
  have hArea := tendsto_nhds_unique hGeom (hAnalytic.congr' (Eventually.of_forall hEq))
  let w : ℝ → ℝ := fun t => h t ^ 2 - g t ^ 2
  have hgPer : Function.Periodic g Real.pi := by
    intro t
    have he : (fun y : ℝ => h (y + Real.pi)) = h := funext hPer
    change deriv h (t + Real.pi) = deriv h t
    rw [← deriv_comp_add_const h Real.pi t, he]
  have hwPer : Function.Periodic w Real.pi := by
    intro t
    have hp : h (t + Real.pi) = h t := hPer t
    simp only [w, hp, hgPer t]
  have hGint {a b : ℝ} (hab : a ≤ b) : IntervalIntegrable (fun t => g t ^ 2) volume a b := by
    refine interval_integrable_measurable_bounded_Ioc hab _ (hgm.pow_const 2) ((L : ℝ) ^ 2) ?_
    intro t _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (g t)) (hgb t) 2
  have hWint {a b : ℝ} (hab : a ≤ b) : IntervalIntegrable w volume a b :=
    ((hLip.continuous.pow 2).intervalIntegrable _ _).sub (hGint hab)
  have hpπ : Real.pi ≤ 2 * Real.pi := by linarith only [Real.pi_pos]
  have hp₂ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hWFull : (∫ t in (0 : ℝ)..(2 * Real.pi), w t) =
      2 * (∫ t in (0 : ℝ)..Real.pi, w t) := by
    have heq : (∫ t in Real.pi..(2 * Real.pi), w t) = ∫ t in (0 : ℝ)..Real.pi, w t := by
      simpa only [two_mul, zero_add] using hwPer.intervalIntegral_add_eq Real.pi 0
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hWint Real.pi_pos.le) (hWint hpπ), heq]
    ring
  change (volume : Measure RealPlane).real K = ∫ t in (0 : ℝ)..Real.pi, w t
  calc
    _ = (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(2 * Real.pi), h t ^ 2) -
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(2 * Real.pi), g t ^ 2) := hArea
    _ = (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(2 * Real.pi), w t) := by
      rw [show (∫ t in (0 : ℝ)..(2 * Real.pi), w t) =
        (∫ t in (0 : ℝ)..(2 * Real.pi), h t ^ 2) -
          (∫ t in (0 : ℝ)..(2 * Real.pi), g t ^ 2)
        from intervalIntegral.integral_sub ((hLip.continuous.pow 2).intervalIntegrable _ _)
          (hGint hp₂)]
      ring
    _ = _ := by rw [hWFull]; ring

/-- The actual ordinary centered planar Blaschke–Santaló theorem and its
positive quadratic ellipse equality classification, with no additional
analytic hypotheses. The EHZ capacity recognition is separate. -/
theorem ordinary_planar_santalo_actual_nonsmooth : EHZOrdinaryPlanarSantalo :=
  ordinary_planar_santalo_from_only_primal_angular_area primal_planar_angular_area_formula

#print axioms primal_planar_angular_area_formula
#print axioms ordinary_planar_santalo_actual_nonsmooth

end EHZQuarterTurn
