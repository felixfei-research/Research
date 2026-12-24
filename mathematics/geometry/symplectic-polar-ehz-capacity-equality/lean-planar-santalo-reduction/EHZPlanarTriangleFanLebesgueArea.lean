import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace EHZQuarterTurn

abbrev RealPlane := ℝ × ℝ

def planeDot (u v : RealPlane) : ℝ := u.1 * v.1 + u.2 * v.2
def planeCross (u v : RealPlane) : ℝ := u.1 * v.2 - u.2 * v.1

def referenceClosedTriangle : Set RealPlane :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1}

theorem referenceClosedTriangle_compact : IsCompact referenceClosedTriangle := by
  have hC : IsClosed referenceClosedTriangle :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  refine (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).of_isClosed_subset hC ?_
  intro x hx
  change 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1 at hx
  exact ⟨⟨hx.1, by linarith only [hx.2.1, hx.2.2]⟩,
    ⟨hx.2.1, by linarith only [hx.1, hx.2.2]⟩⟩

theorem referenceClosedTriangle_area :
    (volume : Measure RealPlane).real referenceClosedTriangle = (1 / 2 : ℝ) := by
  classical
  let T := referenceClosedTriangle
  let f : RealPlane → ℝ := T.indicator (fun _ => (1 : ℝ))
  have hTm : MeasurableSet T := referenceClosedTriangle_compact.measurableSet
  letI : IsFiniteMeasure ((volume : Measure RealPlane).restrict T) :=
    isFiniteMeasure_restrict.mpr referenceClosedTriangle_compact.measure_lt_top.ne
  have hfi : Integrable f (volume : Measure RealPlane) :=
    (integrable_indicator_iff hTm).mpr (integrable_const (1 : ℝ))
  have hV : (volume : Measure RealPlane).real T = ∫ x, f x := by
    dsimp only [f]
    rw [integral_indicator hTm, setIntegral_const, smul_eq_mul, mul_one]
  have hs (x : ℝ) : (∫ y, f (x, y)) =
      (Icc (0 : ℝ) 1).indicator (fun z => 1 - z) x := by
    let U : Set ℝ := {y | (x, y) ∈ T}
    have hU : MeasurableSet U :=
      hTm.preimage (continuous_const.prodMk continuous_id).measurable
    have he : (∫ y, f (x, y)) = (volume : Measure ℝ).real U := by
      change (∫ y, U.indicator (fun _ => (1 : ℝ)) y) = _
      rw [integral_indicator hU, setIntegral_const, smul_eq_mul, mul_one]
    rw [he]
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · have hUU : U = Icc (0 : ℝ) (1 - x) := by
        ext y
        change (0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1) ↔ (0 ≤ y ∧ y ≤ 1 - x)
        exact ⟨fun h => ⟨h.2.1, by linarith only [h.2.2]⟩,
          fun h => ⟨hx.1, h.1, by linarith only [h.2]⟩⟩
      rw [hUU, indicator_of_mem hx, measureReal_def, Real.volume_Icc,
        sub_zero, ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2)]
    · have hUU : U = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr (fun y hy => ?_)
        change 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 at hy
        exact hx ⟨hy.1, by linarith only [hy.2.1, hy.2.2]⟩
      rw [hUU, indicator_of_notMem hx]
      exact measureReal_empty
  have hF : (∫ p : RealPlane, f p) = ∫ x, ∫ y, f (x, y) := integral_prod f hfi
  have hR : (∫ x, ∫ y, f (x, y)) = ∫ x in Icc (0 : ℝ) 1, (1 - x) := by
    simp_rw [hs]
    exact integral_indicator measurableSet_Icc
  have hinterval : (∫ x in Icc (0 : ℝ) 1, (1 - x)) =
      ∫ x in (0 : ℝ)..1, (1 - x) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_Icc_eq_integral_Ioc
  calc
    _ = ∫ x, f x := hV
    _ = ∫ x, ∫ y, f (x, y) := hF
    _ = ∫ x in Icc (0 : ℝ) 1, (1 - x) := hR
    _ = ∫ x in (0 : ℝ)..1, (1 - x) := hinterval
    _ = _ := by
      calc
        _ = (∫ x in (0 : ℝ)..1, (1:ℝ)) - (∫ x in (0:ℝ)..1, x) :=
          intervalIntegral.integral_sub intervalIntegrable_const
            (continuous_id.intervalIntegrable _ _)
        _ = _ := by rw [intervalIntegral.integral_const,integral_id]; norm_num [smul_eq_mul]

def planarTriangleColumns (u v : RealPlane) : RealPlane →ₗ[ℝ] RealPlane :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight u + (LinearMap.snd ℝ ℝ ℝ).smulRight v

theorem planarTriangleColumns_apply (u v p : RealPlane) :
    planarTriangleColumns u v p = p.1 • u + p.2 • v := rfl

theorem planarTriangleColumns_det (u v : RealPlane) :
    LinearMap.det (planarTriangleColumns u v) = planeCross u v := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, planarTriangleColumns_apply,
    Module.Basis.coe_finTwoProd_repr, planeCross]
  ring

def actualPlaneTriangle (u v : RealPlane) : Set RealPlane :=
  planarTriangleColumns u v '' referenceClosedTriangle

theorem actualPlaneTriangle_compact (u v : RealPlane) :
    IsCompact (actualPlaneTriangle u v) :=
  referenceClosedTriangle_compact.image
    (planarTriangleColumns u v).continuous_of_finiteDimensional

theorem actualPlaneTriangle_area (u v : RealPlane) :
    (volume : Measure RealPlane).real (actualPlaneTriangle u v) = |planeCross u v| / 2 := by
  letI : (volume : Measure RealPlane).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  change (((volume : Measure RealPlane)
    (planarTriangleColumns u v '' referenceClosedTriangle))).toReal = _
  rw [Measure.addHaar_image_linearMap, planarTriangleColumns_det,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  change |planeCross u v| * (volume : Measure RealPlane).real referenceClosedTriangle = _
  rw [referenceClosedTriangle_area]
  ring

def planarRadialFan (S : Set RealPlane) : Set RealPlane :=
  {p | ∃ r ∈ Icc (0 : ℝ) 1, ∃ q ∈ S, p = r • q}

def planarFaceSegment (u v : RealPlane) : Set RealPlane :=
  {q | ∃ t ∈ Icc (0 : ℝ) 1, q = (1 - t) • u + t • v}

theorem actualPlaneTriangle_eq_fan_segment (u v : RealPlane) :
    actualPlaneTriangle u v = planarRadialFan (planarFaceSegment u v) := by
  ext p
  constructor
  · rintro ⟨s, hs, rfl⟩
    change 0 ≤ s.1 ∧ 0 ≤ s.2 ∧ s.1 + s.2 ≤ 1 at hs
    by_cases hz : s.1 + s.2 = 0
    · have h1 : s.1 = 0 := by linarith only [hs.2.1, hz, hs.1]
      have h2 : s.2 = 0 := by linarith only [hs.2.1, hz, hs.1]
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, u, ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩, ?_⟩
      · simp
      · simp only [planarTriangleColumns_apply, h1, h2, zero_smul, add_zero]
    let r : ℝ := s.1 + s.2
    have hr : 0 < r := lt_of_le_of_ne (add_nonneg hs.1 hs.2.1) (Ne.symm hz)
    let t : ℝ := s.2 / r
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.2.1 hr.le,
      (div_le_one hr).mpr (by dsimp [r]; linarith only [hs.1])⟩
    refine ⟨r, ⟨hr.le, hs.2.2⟩, (1 - t) • u + t • v, ⟨t, ht, rfl⟩, ?_⟩
    have ht2 : r * t = s.2 := by dsimp only [t]; field_simp [hr.ne']
    have ht1 : r * (1 - t) = s.1 := by
      rw [mul_sub, mul_one, ht2]
      dsimp [r]
      ring
    rw [planarTriangleColumns_apply, smul_add, smul_smul, smul_smul, ht1, ht2]
  · rintro ⟨r, hr, q, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨(r * (1 - t), r * t), ?_, ?_⟩
    · exact ⟨mul_nonneg hr.1 (sub_nonneg.mpr ht.2), mul_nonneg hr.1 ht.1,
        by change r * (1 - t) + r * t ≤ 1; nlinarith only [hr.2]⟩
    · rw [planarTriangleColumns_apply, smul_add, smul_smul, smul_smul]

#print axioms actualPlaneTriangle_area
#print axioms actualPlaneTriangle_eq_fan_segment

end EHZQuarterTurn
