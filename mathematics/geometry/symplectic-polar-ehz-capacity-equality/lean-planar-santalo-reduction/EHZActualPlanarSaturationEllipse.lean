import EHZActualPrimalPlanarAngularAreaFromTangentPolygons
import EHZCapacitySaturationContactBridge

noncomputable section
open Set MeasureTheory
namespace EHZQuarterTurn

/-- The actual closed Euclidean disk in plane coordinates, with product Lebesgue measure. -/
def actualPlaneUnitDisk : Set RealPlane := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

theorem actualPlaneUnitDisk_compact : IsCompact actualPlaneUnitDisk := by
  have hC : IsClosed actualPlaneUnitDisk :=
    isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  refine (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)).of_isClosed_subset hC ?_
  intro p hp
  change p.1 ^ 2 + p.2 ^ 2 ≤ 1 at hp
  have a : p.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.2]
  have b : p.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.1]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith [sq_nonneg (p.1+1),sq_nonneg (p.1-1),sq_nonneg (p.2+1),sq_nonneg (p.2-1)]

theorem actualPlaneUnitDisk_convex : Convex ℝ actualPlaneUnitDisk := by
  intro x hx y hy a b ha hb hab
  change x.1 ^ 2 + x.2 ^ 2 ≤ 1 at hx
  change y.1 ^ 2 + y.2 ^ 2 ≤ 1 at hy
  change (a*x.1+b*y.1)^2+(a*x.2+b*y.2)^2≤1
  have he : (a*x.1+b*y.1)^2+(a*x.2+b*y.2)^2 =
      a*(x.1^2+x.2^2)+b*(y.1^2+y.2^2)-a*b*((x.1-y.1)^2+(x.2-y.2)^2) := by
    nlinarith [congrArg (fun z : ℝ => a*x.1^2*z) hab,
      congrArg (fun z : ℝ => a*x.2^2*z) hab,
      congrArg (fun z : ℝ => b*y.1^2*z) hab,
      congrArg (fun z : ℝ => b*y.2^2*z) hab]
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,
    mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg (x.1-y.1)) (sq_nonneg (x.2-y.2)))]

theorem actualPlaneUnitDisk_symm : ∀ p ∈ actualPlaneUnitDisk, -p ∈ actualPlaneUnitDisk := by
  intro p hp
  change (-p.1)^2+(-p.2)^2 ≤ 1
  change p.1^2+p.2^2 ≤ 1 at hp
  simpa only [even_two.neg_pow] using hp

theorem actualPlaneUnitDisk_zero_interior : (0 : RealPlane) ∈ interior actualPlaneUnitDisk := by
  apply mem_interior_iff_mem_nhds.mpr
  let U : Set RealPlane := {p | p.1^2+p.2^2 < 1}
  have hU : IsOpen U := isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hz : (0 : RealPlane) ∈ U := by norm_num [U]
  exact Filter.mem_of_superset (hU.mem_nhds hz) (fun p hp => by
    change p.1^2+p.2^2≤1
    change p.1^2+p.2^2<1 at hp
    exact hp.le)

theorem actualPlaneUnitDisk_support : actualPlanarAngularSupport actualPlaneUnitDisk = fun _ => 1 := by
  funext t
  have hne : actualPlaneUnitDisk.Nonempty := ⟨0, interior_subset actualPlaneUnitDisk_zero_interior⟩
  have hmax : IsGreatest (angularDot t '' actualPlaneUnitDisk) (1 : ℝ) := by
    constructor
    · refine ⟨(Real.cos t,Real.sin t), ?_, ?_⟩
      · exact (by change Real.cos t ^ 2 + Real.sin t ^ 2 ≤ 1; nlinarith [Real.sin_sq_add_cos_sq t])
      · unfold angularDot
        nlinarith [Real.sin_sq_add_cos_sq t]
    · rintro _ ⟨p,hp,rfl⟩
      change p.1 ^ 2+p.2^2≤1 at hp
      unfold angularDot
      have he : (p.1*Real.cos t+p.2*Real.sin t)^2 + (p.1*Real.sin t-p.2*Real.cos t)^2 =
          p.1^2+p.2^2 := by
        nlinarith [congrArg (fun z : ℝ => p.1^2*z) (Real.sin_sq_add_cos_sq t),
          congrArg (fun z : ℝ => p.2^2*z) (Real.sin_sq_add_cos_sq t)]
      nlinarith [sq_nonneg (p.1*Real.sin t-p.2*Real.cos t)]
  exact (angularSupport_isGreatest _ actualPlaneUnitDisk_compact hne t).unique hmax

theorem actualPlaneUnitDisk_area : (volume : Measure RealPlane).real actualPlaneUnitDisk = Real.pi := by
  have h := primal_planar_angular_area_formula actualPlaneUnitDisk actualPlaneUnitDisk_compact
    actualPlaneUnitDisk_convex actualPlaneUnitDisk_symm actualPlaneUnitDisk_zero_interior
  change (volume : Measure RealPlane).real actualPlaneUnitDisk =
    ∫ t in (0 : ℝ)..Real.pi, actualPlanarAngularSupport actualPlaneUnitDisk t ^ 2 -
      deriv (actualPlanarAngularSupport actualPlaneUnitDisk) t ^ 2 at h
  rw [actualPlaneUnitDisk_support] at h
  simp only [deriv_const, one_pow, zero_pow (by decide : 2 ≠ 0), sub_zero] at h
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using h

/-- A general positive quadratic ellipse has the true Lebesgue area determined
by its determinant, so the area-pi condition fixes the determinant exactly. -/
theorem actualPositiveEllipse_area (a b c : ℝ) (ha : 0 < a) (hD : 0 < a*c-b^2) :
    (volume : Measure RealPlane).real {p | normalizedEllipseQ a b c p.1 p.2 ≤ 1} =
      Real.pi / Real.sqrt (a*c-b^2) := by
  let r := Real.sqrt a
  let d := Real.sqrt (a*c-b^2)
  have hr : 0 < r := Real.sqrt_pos.mpr ha
  have hd : 0 < d := Real.sqrt_pos.mpr hD
  have hr2 : r^2=a := Real.sq_sqrt ha.le
  have hd2 : d^2=a*c-b^2 := Real.sq_sqrt hD.le
  let u : RealPlane := (r,0)
  let v : RealPlane := (b/r,d/r)
  let T := planarTriangleColumns u v
  have hdet : LinearMap.det T = d := by
    rw [planarTriangleColumns_det]
    change r*(d/r)-0*(b/r)=d
    field_simp [hr.ne'] <;> ring
  have hnorm (p : RealPlane) : (T p).1^2+(T p).2^2 = normalizedEllipseQ a b c p.1 p.2 := by
    change (p.1*r+p.2*(b/r))^2+(p.1*0+p.2*(d/r))^2=_
    unfold normalizedEllipseQ
    field_simp [hr.ne']
    nlinarith [congrArg (fun z : ℝ => p.1^2*r^2*z) hr2,
      congrArg (fun z : ℝ => p.1*p.2*b*z) hr2,
      congrArg (fun z : ℝ => p.2^2*z) hd2,
      congrArg (fun z : ℝ => c*p.2^2*z) hr2]
  have hP : {p : RealPlane | normalizedEllipseQ a b c p.1 p.2 ≤ 1} =
      T ⁻¹' actualPlaneUnitDisk := by
    ext p
    change normalizedEllipseQ a b c p.1 p.2 ≤ 1 ↔ (T p).1^2+(T p).2^2≤1
    rw [hnorm]
  letI : (volume : Measure RealPlane).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  have hdn : LinearMap.det T ≠ 0 := by rw [hdet]; exact hd.ne'
  rw [hP,measureReal_def,Measure.addHaar_preimage_linearMap (volume : Measure RealPlane) hdn,
      hdet, abs_of_pos (inv_pos.mpr hd), ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hd.le)]
  change d⁻¹ * (volume : Measure RealPlane).real actualPlaneUnitDisk = _
  rw [actualPlaneUnitDisk_area]
  ring

/-- Actual planar saturation converts to symplectic self-polarity and an
area-pi ellipse. No proxy for the geometry in the two inequalities. -/
theorem actualPlanarSaturation_is_normalized_ellipse
    (K : Set RealPlane) (hK : IsCompact K) (hKV : Convex ℝ K)
    (hSym : ∀ p ∈ K, -p ∈ K) (h0 : 0 ∈ interior K)
    (hA : Real.pi ≤ (volume : Measure RealPlane).real K)
    (hP : Real.pi ≤ (volume : Measure RealPlane).real (planarCoordinateSymplecticPolar K)) :
    (∃ a b c : ℝ, 0<a ∧ a*c-b^2=1 ∧ K={p | normalizedEllipseQ a b c p.1 p.2≤1}) ∧
      K=planarCoordinateSymplecticPolar K := by
  have hEq := planar_symplectic_polar_area_eq_euclidean_polar_area K
  obtain ⟨h_bound,h_case⟩ := ordinary_planar_santalo_actual_nonsmooth K hK hKV hSym h0
  have hPs : Real.pi ≤ (volume : Measure RealPlane).real (planarCoordinateEuclideanPolar K) := hEq ▸ hP
  obtain ⟨h1,h2⟩ := actual_reduction_areas_saturate _ _ hA hPs h_bound
  have hProd : (volume : Measure RealPlane).real K *
      (volume : Measure RealPlane).real (planarCoordinateEuclideanPolar K)=Real.pi^2 := by rw [h1,h2]; ring
  obtain ⟨a,b,c,ha,hd,hQ⟩ := h_case hProd
  have hvol := actualPositiveEllipse_area a b c ha hd
  rw [← hQ,h1] at hvol
  have hds : Real.sqrt (a*c-b^2) = 1 := by
    have hx := (eq_div_iff (Real.sqrt_pos.mpr hd).ne').mp hvol
    exact mul_left_cancel₀ Real.pi_pos.ne' (by simpa only [mul_one] using hx : Real.pi*Real.sqrt (a*c-b^2)=Real.pi*1)
  have hdet : a*c-b^2=1 := by
    have hsq := Real.sq_sqrt hd.le
    rw [hds] at hsq
    nlinarith
  refine ⟨⟨a,b,c,ha,hdet,hQ⟩,?_⟩
  rw [hQ]
  ext p
  change normalizedEllipseQ a b c p.1 p.2≤1 ↔
    ∀ u : RealPlane, normalizedEllipseQ a b c u.1 u.2≤1 →
        u.1*p.2-u.2*p.1≤1
  exact ⟨fun hp u hu => (normalized_planar_ellipse_is_symplectic_self_polar a b c ha hdet p.1 p.2).mpr hp _ _ hu,
    fun hp => (normalized_planar_ellipse_is_symplectic_self_polar a b c ha hdet p.1 p.2).mp
       (fun x y h => hp (x,y) h)⟩

end EHZQuarterTurn

#print axioms EHZQuarterTurn.actualPlaneUnitDisk_area
#print axioms EHZQuarterTurn.actualPositiveEllipse_area
#print axioms EHZQuarterTurn.actualPlanarSaturation_is_normalized_ellipse
