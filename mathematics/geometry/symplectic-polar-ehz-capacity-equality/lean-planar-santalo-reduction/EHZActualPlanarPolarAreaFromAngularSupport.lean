import EHZPlanarSantaloActualSupportData
import EHZPlanarSymplecticPolarEuclideanArea
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

noncomputable section
open Set MeasureTheory

namespace EHZQuarterTurn

private theorem angular_polar_closed (K : Set (ℝ × ℝ)) :
    IsClosed (planarCoordinateEuclideanPolar K) := by
  have he : planarCoordinateEuclideanPolar K =
      ⋂ x : K, {p : ℝ × ℝ | x.1.1 * p.1 + x.1.2 * p.2 ≤ 1} := by
    ext p
    constructor
    · intro hp
      refine mem_iInter.mpr (fun x => ?_)
      exact hp x.1 x.2
    · intro hp x hx
      exact mem_iInter.mp hp ⟨x, hx⟩
  rw [he]
  exact isClosed_iInter (fun x => isClosed_le
    ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
    continuous_const)

private theorem angular_polar_radial (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hne : K.Nonempty)
    (t r : ℝ) (hr : 0 ≤ r) (hp : 0 < actualPlanarAngularSupport K t) :
    (r * Real.cos t, r * Real.sin t) ∈ planarCoordinateEuclideanPolar K ↔
      r ≤ 1 / actualPlanarAngularSupport K t := by
  rw [le_div_iff₀ hp]
  have hform (p : ℝ × ℝ) : p.1 * (r * Real.cos t) + p.2 * (r * Real.sin t) =
      r * angularDot t p := by
    unfold angularDot
    ring
  constructor
  · intro h
    obtain ⟨p, hpk, he⟩ := (angularSupport_isGreatest K hK hne t).1
    have hp' := h p hpk
    change p.1 * (r * Real.cos t) + p.2 * (r * Real.sin t) ≤ 1 at hp'
    rwa [hform, he] at hp'
  · intro h p hpk
    change p.1 * (r * Real.cos t) + p.2 * (r * Real.sin t) ≤ 1
    rw [hform]
    exact (mul_le_mul_of_nonneg_left
      ((angularSupport_isGreatest K hK hne t).2 ⟨p, hpk, rfl⟩) hr).trans h

/-- The polar area is exactly the half-period integral of the reciprocal
squared support of the original body. This uses the actual product
Lebesgue measure and literal dot-product polar. -/
theorem actual_planar_euclidean_polar_area_eq_angular_integral
    (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (hSym : ∀ p ∈ K, -p ∈ K) (h0 : (0 : ℝ × ℝ) ∈ interior K) :
    (volume : Measure (ℝ × ℝ)).real (planarCoordinateEuclideanPolar K) =
      ∫ t in (0 : ℝ)..Real.pi, 1 / (actualPlanarAngularSupport K t) ^ 2 := by
  let h := actualPlanarAngularSupport K
  obtain ⟨L, m, _M, hm, hlow, _hup, hLip, hPer, _hdm, _hdb, _hdae⟩ :=
    actual_planar_support_nonsmooth_data K hK hSym h0
  have hp (t : ℝ) : 0 < h t := hm.trans_le (hlow t)
  have hne : K.Nonempty := ⟨0, interior_subset h0⟩
  let ρ : ℝ → ℝ := fun t => 1 / h t
  let R : ℝ := 1 / m
  let Θ : Set ℝ := Ioo (-Real.pi) Real.pi
  let J : Set ℝ := Ioc 0 R
  let P := planarCoordinateEuclideanPolar K
  have hPm : MeasurableSet P := (angular_polar_closed K).measurableSet
  have hR : 0 < R := div_pos zero_lt_one hm
  have hρpos (t : ℝ) : 0 < ρ t := div_pos zero_lt_one (hp t)
  have hρle (t : ℝ) : ρ t ≤ R := div_le_div_of_nonneg_left zero_le_one hm (hlow t)
  have hρc : Continuous ρ := continuous_const.div hLip.continuous (fun t => (hp t).ne')
  let f : ℝ × ℝ → ℝ := P.indicator (fun _ => (1 : ℝ))
  let g : ℝ × ℝ → ℝ := fun p => if p.1 ≤ ρ p.2 then p.1 else 0
  have harea : (volume : Measure (ℝ × ℝ)).real P = ∫ z, f z := by
    dsimp only [f]
    rw [integral_indicator hPm, setIntegral_const, smul_eq_mul, mul_one]
  have hrectM : MeasurableSet (J ×ˢ Θ) := measurableSet_Ioc.prod measurableSet_Ioo
  have htargetM : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hbase : (∫ p in polarCoord.target, p.1 • f (polarCoord.symm p)) =
      ∫ p in J ×ˢ Θ, g p := by
    rw [← integral_indicator htargetM, ← integral_indicator hrectM]
    apply integral_congr_ae
    filter_upwards [] with p
    by_cases hpΘ : p.2 ∈ Θ
    · by_cases hr : 0 < p.1
      · have ht : p ∈ polarCoord.target := ⟨hr, hpΘ⟩
        rw [indicator_of_mem ht]
        have hmrad : polarCoord.symm p ∈ P ↔ p.1 ≤ ρ p.2 :=
          angular_polar_radial K hK hne p.2 p.1 hr.le (hp p.2)
        by_cases hcap : p.1 ≤ ρ p.2
        · have hj : p ∈ J ×ˢ Θ := ⟨⟨hr, hcap.trans (hρle _)⟩, hpΘ⟩
          rw [indicator_of_mem hj]
          simp only [f, g, indicator_of_mem (hmrad.mpr hcap), if_pos hcap, smul_eq_mul, mul_one]
        · have hno : polarCoord.symm p ∉ P := fun e => hcap (hmrad.mp e)
          simp only [f, indicator_of_notMem hno, smul_zero]
          by_cases hj : p ∈ J ×ˢ Θ
          · simp only [indicator_of_mem hj, g, if_neg hcap]
          · rw [indicator_of_notMem hj]
      · have ht : p ∉ polarCoord.target := fun hmem => hr hmem.1
        have hj : p ∉ J ×ˢ Θ := fun hmem => hr hmem.1.1
        rw [indicator_of_notMem ht, indicator_of_notMem hj]
    · have ht : p ∉ polarCoord.target := fun hmem => hpΘ hmem.2
      have hj : p ∉ J ×ˢ Θ := fun hmem => hpΘ hmem.2
      rw [indicator_of_notMem ht, indicator_of_notMem hj]
  let g' : ℝ × ℝ → ℝ := fun p => g p.swap
  have hg'm : Measurable g' := by
    change Measurable (fun p : ℝ × ℝ => if p.2 ≤ ρ p.1 then p.2 else 0)
    exact Measurable.ite (measurableSet_le measurable_snd
      (hρc.measurable.comp measurable_fst)) measurable_snd measurable_const
  have hΘJm : MeasurableSet (Θ ×ˢ J) := measurableSet_Ioo.prod measurableSet_Ioc
  have hΘJR : (volume : Measure (ℝ × ℝ)) (Θ ×ˢ J) < ⊤ :=
    (measure_mono (Set.prod_mono Ioo_subset_Icc_self Ioc_subset_Icc_self)).trans_lt
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hgi : IntegrableOn g' (Θ ×ˢ J) ((volume : Measure ℝ).prod volume) := by
    change IntegrableOn g' (Θ ×ˢ J) (volume : Measure (ℝ × ℝ))
    apply IntegrableOn.of_bound hΘJR hg'm.aestronglyMeasurable R
    refine ae_restrict_of_forall_mem hΘJm (fun p hp' => ?_)
    have hrp : 0 < p.2 := hp'.2.1
    have hrle : p.2 ≤ R := hp'.2.2
    change ‖(if p.2 ≤ ρ p.1 then p.2 else 0 : ℝ)‖ ≤ R
    split_ifs
    · simpa only [Real.norm_eq_abs, abs_of_pos hrp] using hrle
    · simpa only [norm_zero] using hR.le
  have hradial (t : ℝ) : (∫ r in J, g' (t, r)) = (ρ t) ^ 2 / 2 := by
    have hEq : (∫ r in J, g' (t, r)) = ∫ r in Ioc 0 (ρ t), r := by
      rw [← integral_indicator (show MeasurableSet J from measurableSet_Ioc),
        ← integral_indicator (measurableSet_Ioc : MeasurableSet (Ioc 0 (ρ t)))]
      apply integral_congr_ae
      filter_upwards [] with r
      by_cases hj : r ∈ J
      · rw [indicator_of_mem hj]
        have hr : 0 < r := hj.1
        by_cases hh : r ≤ ρ t
        · rw [indicator_of_mem (show r ∈ Ioc 0 (ρ t) from ⟨hr, hh⟩)]
          simp only [g', g, Prod.swap_prod_mk, if_pos hh]
        · rw [indicator_of_notMem (show r ∉ Ioc 0 (ρ t) from fun h => hh h.2)]
          simp only [g', g, Prod.swap_prod_mk, if_neg hh]
      · rw [indicator_of_notMem hj,
          indicator_of_notMem (show r ∉ Ioc 0 (ρ t) from
            fun h => hj ⟨h.1, h.2.trans (hρle t)⟩)]
    rw [hEq, ← intervalIntegral.integral_of_le (hρpos t).le, integral_id] <;> ring
  let k : ℝ → ℝ := fun t => (ρ t) ^ 2 / 2
  have hkc : Continuous k := (hρc.pow 2).div_const 2
  have hkPer : Function.Periodic k Real.pi := by
    intro t
    dsimp only [k, ρ]
    rw [show h (t+Real.pi) = h t from hPer t]
  have hΘ : (∫ t in Θ, k t) = ∫ t in -Real.pi..Real.pi, k t := by
    rw [intervalIntegral.integral_of_le (by linarith only [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    exact setIntegral_congr_set Ioo_ae_eq_Ioc
  have hkHalf : (∫ t in -Real.pi..Real.pi, k t) = 2 * (∫ t in (0 : ℝ)..Real.pi, k t) := by
    have he : (∫ t in -Real.pi..(0 : ℝ), k t) = ∫ t in (0 : ℝ)..Real.pi, k t := by
      simpa only [neg_add_cancel, zero_add] using hkPer.intervalIntegral_add_eq (-Real.pi) 0
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hkc.intervalIntegrable (-Real.pi) 0) (hkc.intervalIntegrable 0 Real.pi), he]
    ring
  have hkDef : (∫ t in (0 : ℝ)..Real.pi, k t) =
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..Real.pi, 1 / h t ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [k, ρ]
    field_simp [(hp t).ne'] <;> ring
  calc
    (volume : Measure (ℝ × ℝ)).real P = ∫ z, f z := harea
    _ = ∫ z in polarCoord.target, z.1 • f (polarCoord.symm z) :=
      (integral_comp_polarCoord_symm f).symm
    _ = ∫ z in J ×ˢ Θ, g z := hbase
    _ = ∫ z in Θ ×ˢ J, g' z :=
      (setIntegral_prod_swap (μ := (volume : Measure ℝ)) (ν := volume) J Θ g).symm
    _ = ∫ t in Θ, ∫ r in J, g' (t, r) := setIntegral_prod g' hgi
    _ = ∫ t in Θ, k t := integral_congr_ae (Filter.Eventually.of_forall hradial)
    _ = ∫ t in -Real.pi..Real.pi, k t := hΘ
    _ = 2 * (∫ t in (0 : ℝ)..Real.pi, k t) := hkHalf
    _ = _ := by rw [hkDef]; ring

#print axioms actual_planar_euclidean_polar_area_eq_angular_integral

end EHZQuarterTurn
