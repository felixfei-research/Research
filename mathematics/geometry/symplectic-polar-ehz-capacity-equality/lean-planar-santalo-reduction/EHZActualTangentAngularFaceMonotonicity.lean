import EHZPlanarSantaloFirstHarmonicEllipse
import EHZActualFiniteHalfplaneBodyTriangleFan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

noncomputable section
open Set
namespace EHZQuarterTurn

def planeNormal (t : ℝ) : RealPlane := (Real.cos t, Real.sin t)
def planeTangent (t : ℝ) : RealPlane := (-Real.sin t, Real.cos t)
def planeTangentCoordinate (t : ℝ) (p : RealPlane) : ℝ :=
  planeDot (planeTangent t) p

def planeTangentPoint (t H s : ℝ) : RealPlane :=
  H • planeNormal t + s • planeTangent t

theorem plane_normal_dot_eq_angularDot (t : ℝ) (p : RealPlane) :
    planeDot (planeNormal t) p = angularDot t p := by
  unfold planeDot planeNormal angularDot
  ring

theorem plane_normal_unit (t : ℝ) : planeDot (planeNormal t) (planeNormal t) = 1 := by
  change Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1
  nlinarith only [Real.sin_sq_add_cos_sq t]

theorem plane_angularDot_add (t a : ℝ) (p : RealPlane) :
    angularDot (t + a) p = angularDot t p * Real.cos a +
      planeTangentCoordinate t p * Real.sin a := by
  unfold angularDot planeTangentCoordinate planeDot planeTangent
  rw [Real.cos_add, Real.sin_add]
  ring

theorem plane_tangentPoint_coordinates (t H s : ℝ) :
    angularDot t (planeTangentPoint t H s) = H ∧
      planeTangentCoordinate t (planeTangentPoint t H s) = s := by
  constructor
  · change (H * Real.cos t + s * -Real.sin t) * Real.cos t +
      (H * Real.sin t + s * Real.cos t) * Real.sin t = H
    nlinarith only [congrArg (fun u : ℝ => H * u) (Real.sin_sq_add_cos_sq t)]
  · change -Real.sin t * (H * Real.cos t + s * -Real.sin t) +
      Real.cos t * (H * Real.sin t + s * Real.cos t) = s
    nlinarith only [congrArg (fun u : ℝ => s * u) (Real.sin_sq_add_cos_sq t)]

theorem plane_tangentPoint_recovers (t : ℝ) (p : RealPlane) :
    planeTangentPoint t (angularDot t p) (planeTangentCoordinate t p) = p := by
  apply Prod.ext
  · change ((p.1 * Real.cos t + p.2 * Real.sin t) * Real.cos t +
      (-Real.sin t * p.1 + Real.cos t * p.2) * -Real.sin t) = p.1
    nlinarith only [congrArg (fun x : ℝ => p.1 * x) (Real.sin_sq_add_cos_sq t)]
  · change ((p.1 * Real.cos t + p.2 * Real.sin t) * Real.sin t +
      (-Real.sin t * p.1 + Real.cos t * p.2) * Real.cos t) = p.2
    nlinarith only [congrArg (fun x : ℝ => p.2 * x) (Real.sin_sq_add_cos_sq t)]

theorem plane_tangentPoint_cross (t H a b : ℝ) :
    planeCross (planeTangentPoint t H a) (planeTangentPoint t H b) = H * (b - a) := by
  change (H * Real.cos t + a * -Real.sin t) * (H * Real.sin t + b * Real.cos t) -
    (H * Real.sin t + a * Real.cos t) * (H * Real.cos t + b * -Real.sin t) =
      H * (b - a)
  nlinarith only [congrArg (fun x : ℝ => H * (b - a) * x) (Real.sin_sq_add_cos_sq t)]

theorem plane_signed_angularDot (t a e : ℝ) (he : e = 1 ∨ e = -1) (p : RealPlane) :
    angularDot (t + e * a) p = angularDot t p * Real.cos a +
      (e * planeTangentCoordinate t p) * Real.sin a := by
  rcases he with rfl | rfl
  · simp only [one_mul]
    exact plane_angularDot_add t a p
  · simp only [neg_one_mul, plane_angularDot_add, Real.cos_neg, Real.sin_neg]
    ring

/-- The nearest supporting inequality on either side implies every farther
one on the same open semicircle, for points on the fixed support line.
This is the cotangent ordering, proved after clearing its positive
denominator. K enters only through its actual attained support. -/
theorem nearest_tangent_constraint_dominates_same_semicircle
    (K : Set RealPlane) (hK : IsCompact K) (hne : K.Nonempty)
    (t d a e s : ℝ) (hd : 0 < d) (hda : d ≤ a) (ha : a < Real.pi)
    (he : e = 1 ∨ e = -1)
    (hnear : angularDot (t + e * d)
      (planeTangentPoint t (actualPlanarAngularSupport K t) s) ≤
        actualPlanarAngularSupport K (t + e * d)) :
    angularDot (t + e * a) (planeTangentPoint t (actualPlanarAngularSupport K t) s) ≤
      actualPlanarAngularSupport K (t + e * a) := by
  let H := actualPlanarAngularSupport K t
  let w := planeTangentPoint t H s
  obtain ⟨p, hpK, hpmax⟩ := (angularSupport_isGreatest K hK hne (t + e * d)).1
  have hp0 : angularDot t p ≤ H :=
    (angularSupport_isGreatest K hK hne t).2 ⟨p, hpK, rfl⟩
  have hnear' : angularDot (t + e * d) w ≤ angularDot (t + e * d) p := by
    rw [hpmax]
    exact hnear
  have hsd : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd (hda.trans_lt ha)
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi (hd.trans_le hda) ha
  have hDiff : Real.sin (d - a) ≤ 0 := by
    have ha0 : 0 ≤ a - d := sub_nonneg.mpr hda
    have haπ : a - d ≤ Real.pi := by linarith only [ha, hd]
    rw [show d - a = -(a - d) by ring, Real.sin_neg]
    exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi ha0 haπ)
  have hx : angularDot t w = H := (plane_tangentPoint_coordinates t H s).1
  have ht : planeTangentCoordinate t w = s := (plane_tangentPoint_coordinates t H s).2
  have hprod : Real.sin d * (angularDot (t + e * a) w - angularDot (t + e * a) p) =
      (H - angularDot t p) * Real.sin (d - a) +
        Real.sin a * (angularDot (t + e * d) w - angularDot (t + e * d) p) := by
    simp only [plane_signed_angularDot t a e he, plane_signed_angularDot t d e he,
      hx, ht, Real.sin_sub]
    ring
  have hnonpos : Real.sin d * (angularDot (t + e * a) w - angularDot (t + e * a) p) ≤ 0 := by
    rw [hprod]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp0) hDiff)
      (mul_nonpos_of_nonneg_of_nonpos hsa.le (sub_nonpos.mpr hnear'))
  have hgap : angularDot (t + e * a) w ≤ angularDot (t + e * a) p := by
    by_contra! hn
    exact (not_lt_of_ge hnonpos) (mul_pos hsd (sub_pos.mpr hn))
  exact hgap.trans ((angularSupport_isGreatest K hK hne (t + e * a)).2 ⟨p, hpK, rfl⟩)

theorem planeTangentPoint_affineSegment (t H s a b : ℝ) (hab : a ≤ b) :
    planeTangentPoint t H s ∈
      planarFaceSegment (planeTangentPoint t H a) (planeTangentPoint t H b) ↔
      s ∈ Icc a b := by
  constructor
  · rintro ⟨r, hr, he⟩
    have hcoord := congrArg (planeTangentCoordinate t) he
    have hcoord' : s = (1 - r) * a + r * b := by
      have h1 := (plane_tangentPoint_coordinates t H s).2
      rw [h1] at hcoord
      have hl : planeTangentCoordinate t
          ((1 - r) • planeTangentPoint t H a + r • planeTangentPoint t H b) =
          (1 - r) * planeTangentCoordinate t (planeTangentPoint t H a) +
            r * planeTangentCoordinate t (planeTangentPoint t H b) := by
        unfold planeTangentCoordinate planeDot planeTangent
        change -Real.sin t * ((1 - r) * (planeTangentPoint t H a).1 +
          r * (planeTangentPoint t H b).1) + Real.cos t * ((1 - r) *
          (planeTangentPoint t H a).2 + r * (planeTangentPoint t H b).2) = _
        ring
      simpa only [hl, (plane_tangentPoint_coordinates t H a).2,
        (plane_tangentPoint_coordinates t H b).2] using hcoord
    rw [hcoord']
    exact ⟨by nlinarith only [mul_nonneg hr.1 (sub_nonneg.mpr hab)],
      by nlinarith only [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hab)]⟩
  · intro hs
    by_cases h : a = b
    · have hsa : s = a := le_antisymm (hs.2.trans_eq h.symm) hs.1
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp only [hsa, sub_zero, one_smul, zero_smul, add_zero]
    · let r : ℝ := (s - a) / (b - a)
      have haB : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab h)
      have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hs.1) haB.le,
        (div_le_one haB).mpr (sub_le_sub_right hs.2 a)⟩
      have hre : (1 - r) * a + r * b = s := by
        have hmul : r * (b - a) = s - a := div_mul_cancel₀ _ haB.ne'
        nlinarith only [hmul]
      refine ⟨r, hrI, Prod.ext ?_ ?_⟩
      · change H * Real.cos t + s * -Real.sin t =
          (1 - r) * (H * Real.cos t + a * -Real.sin t) +
            r * (H * Real.cos t + b * -Real.sin t)
        nlinarith only [congrArg (fun u : ℝ => u * -Real.sin t) hre]
      · change H * Real.sin t + s * Real.cos t =
          (1 - r) * (H * Real.sin t + a * Real.cos t) +
            r * (H * Real.sin t + b * Real.cos t)
        nlinarith only [congrArg (fun u : ℝ => u * Real.cos t) hre]

#print axioms nearest_tangent_constraint_dominates_same_semicircle

end EHZQuarterTurn
