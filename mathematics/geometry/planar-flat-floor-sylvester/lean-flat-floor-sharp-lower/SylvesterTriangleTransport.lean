import SylvesterTriangleCap

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace SylvesterTriangle
theorem subbody_prob_chart (K : NormalBody) {a z s u : ℝ} (hz : 0 < z) (hs : s ≠ 0)
    (hA : (u,0) ∈ K.carrier) (hB : (u+a*z,z) ∈ K.carrier)
    (hv : volume (closedSubbody K a z s u) ≠ 0) :
    ∃ N : NormalBody, ∃ E : Plane ≃ᵃ[ℝ] Plane,
      N.carrier = E '' closedSubbody K a z s u ∧ E (u,0)=(0,0) ∧ E (u+a*z,z)=(1,0) ∧ ∀ m,
      successProbability m (closedSubbody K a z s u) (u,0) (u+a*z,z) =
        successProbability m N.carrier (0,0) (1,0) := by
  let T := closedSubbody K a z s u
  let e := chart a z s u hz.ne' hs
  let U := e '' T
  have hc : IsCompact T := closedSubbody_compact K a z s u
  have hcu : IsCompact U := hc.image (affineHomeo e).continuous
  have hvol : volume U ≠ 0 := by
    let f := (affineHomeo e).toMeasurableEquiv
    have hh := congrArg (fun (μ : Measure Plane) => μ (f '' T)) (affine_map_volume e)
    change (Measure.map f volume) (f '' T) = (ENNReal.ofReal |(LinearMap.det e.linear.toLinearMap)⁻¹| • (volume : Measure Plane)) (f '' T) at hh
    rw [MeasurableEquiv.map_apply,MeasurableEquiv.preimage_image,Measure.smul_apply,smul_eq_mul] at hh
    intro hz'
    change volume (f '' T)=0 at hz'
    rw [hz',mul_zero] at hh
    exact hv hh
  obtain ⟨N,e₂,hNcar,hNa,hNb,hN⟩ := normalize_horizontal_exists U hcu
    ((closedSubbody_convex K a z s u).affine_image e.toAffineMap)
    hvol hcu.measure_ne_top (subbody_chart_up K hz hs) (subbody_chart_floor K hz hs hA hB)
  have h₁ : e (u,0)=(0,0) := by dsimp [e]; rw [chart_apply]; simp
  have h₂ : e (u+a*z,z)=(1,0) := by dsimp [e]; rw [chart_apply]; simp [hz.ne']
  have hT : N.carrier=(e.trans e₂) '' T := by rw [hNcar]; exact image_image _ _ _
  refine ⟨N,e.trans e₂,hT,?_ ,?_ ,?_⟩
  · change e₂ (e (u,0))=(0,0)
    rw [h₁,hNa]
  · change e₂ (e (u+a*z,z))=(1,0)
    rw [h₂,hNb]
  · intro m
    have hQ := affine_successProbability e m T hc.isClosed.measurableSet hv hc.measure_ne_top (u,0) (u+a*z,z)
    rw [h₁,h₂] at hQ
    exact hQ.symm.trans (hN m)


theorem subbody_triangle_prob (K : NormalBody) {a z s u : ℝ} (hz : 0 < z) (hs : s ≠ 0)
    (hA : (u,0) ∈ K.carrier) (hB : (u+a*z,z) ∈ K.carrier)
    (hv : volume (closedSubbody K a z s u) ≠ 0)
    (P : Plane) (hT : closedSubbody K a z s u = convexHull ℝ ({(u,0),(u+a*z,z),P} : Set Plane)) :
    ∃ N : NormalBody, N.isTriangle ∧ ∀ m,
      successProbability m (closedSubbody K a z s u) (u,0) (u+a*z,z) =
        successProbability m N.carrier (0,0) (1,0) := by
  obtain ⟨N,E,hN,h₁,h₂,h⟩ := subbody_prob_chart K hz hs hA hB hv
  refine ⟨N,N.triangle_of_three (E P) ?_,h⟩
  rw [hN,hT]
  change E.toAffineMap '' convexHull ℝ ({(u,0),(u+a*z,z),P} : Set Plane) = _
  rw [E.toAffineMap.image_convexHull]
  change convexHull ℝ (E '' ({(u,0),(u+a*z,z),P} : Set Plane)) = _
  rw [image_insert_eq,image_insert_eq,image_singleton,h₁,h₂]

namespace NormalBody
theorem triangle_caps (K : NormalBody) (hT : K.isTriangle)
    {a z : ℝ} (hz : 0 < z) (hzH : z < K.height)
    (hp : a*z ∈ Ioo (K.left z) (K.right z)) :
    (∃ L : NormalBody, L.isTriangle ∧ ∀ m,
      successProbability m (leftCap K.carrier a z) (0,0) (a*z,z) =
        successProbability m L.carrier (0,0) (1,0)) ∧
    (∃ R : NormalBody, R.isTriangle ∧ ∀ m,
      successProbability m (rightCap K.carrier a z) (1,0) (a*z,z) =
        successProbability m R.carrier (0,0) (1,0)) := by
  obtain ⟨x,hx⟩ := hT
  have hA : ((0,0):Plane) ∈ K.carrier := (K.floor 0).mpr ⟨le_rfl,zero_le_one⟩
  have hB : ((1,0):Plane) ∈ K.carrier := (K.floor 1).mpr ⟨zero_le_one,le_rfl⟩
  have hP : (a*z,z) ∈ K.carrier := by
    change a*z ∈ K.slice z
    rw [(K.endpoints ⟨hz.le,hzH.le⟩).2.2]
    exact ⟨hp.1.le,hp.2.le⟩
  have za : (1/z)*z=1 := by field_simp
  have zb : 1+(a-1/z)*z=a*z := by nlinarith
  have hpL : 0 < volume (leftCap K.carrier a z) :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (div_pos (mul_pos hz (sub_pos.mpr hp.1)) (by norm_num)))
      (K.left_cap_area_lower hz hzH.le ⟨hp.1.le,hp.2.le⟩)
  have hpR : 0 < volume (rightCap K.carrier a z) :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (div_pos (mul_pos hz (sub_pos.mpr hp.2)) (by norm_num)))
      (K.right_cap_area_lower hz hzH.le ⟨hp.1.le,hp.2.le⟩)
  have hL := open_closed_ae K a z (-1) 0 (by norm_num)
  have hR := open_closed_ae K (a-1/z) z 1 1 (by norm_num)
  rw [left_openSubbody] at hL
  rw [right_openSubbody] at hR
  obtain ⟨L,hLt,hL'⟩ := subbody_triangle_prob K hz (show (-1:ℝ) ≠ 0 by norm_num) hA
    (by simpa using hP) (measure_congr hL ▸ hpL.ne') (K.left z,z) (by
      rw [K.left_closed_triangle hz hzH hx hp,zero_add]
      congr 1
      ext p; simp only [mem_insert_iff,mem_singleton_iff]; tauto)
  obtain ⟨R,hRt,hR'⟩ := subbody_triangle_prob K hz (show (1:ℝ) ≠ 0 by norm_num) hB
    (by simpa only [zb] using hP) (measure_congr hR ▸ hpR.ne') (K.right z,z) (by
      rw [K.right_closed_triangle hz hzH hx hp,zb])
  exact ⟨⟨L,hLt,fun m => by rw [measure_ae_eq_preserves_success hL]; simpa using hL' m⟩,
    ⟨R,hRt,fun m => by rw [measure_ae_eq_preserves_success hR]; simpa only [zb] using hR' m⟩⟩

theorem triangle_cap_volumes (K : NormalBody) (hT : K.isTriangle)
    {a z : ℝ} (hz : 0 < z) (hzH : z < K.height)
    (hp : a*z ∈ Ioo (K.left z) (K.right z)) :
    volume (leftCap K.carrier a z) = ENNReal.ofReal (z*(a*z-K.left z)/2) ∧
    volume (rightCap K.carrier a z) = ENNReal.ofReal (z*(K.right z-a*z)/2) := by
  obtain ⟨x,hx⟩ := hT
  constructor
  · rw [← K.leftWedge_volume hz hp.1.le]
    congr 1
    apply Subset.antisymm _ (K.leftWedge_subset hz hzH.le hp.2.le)
    intro p h
    have hs : p.2 ∈ Icc 0 K.height := ⟨h.1.2.1.le,h.1.2.2.le.trans hzH.le⟩
    have hl := (K.triangle_slices hx hs).1
    have hzl := (K.triangle_slices hx ⟨hz.le,hzH.le⟩).1
    have H : p.1 ∈ K.slice p.2 := h.1.1
    rw [(K.endpoints hs).2.2,hl] at H
    refine ⟨h.1.2,?_,h.2⟩
    change (p.2/z)*K.left z ≤ p.1
    rw [hzl]
    have hh : (p.2/z)*(x/K.height*z)=x/K.height*p.2 := by field_simp <;> ring
    rw [hh]; exact H.1
  · rw [← K.rightWedge_volume hz hp.2.le]
    congr 1
    apply Subset.antisymm _ (K.rightWedge_subset hz hzH.le hp.1.le)
    intro p h
    have hs : p.2 ∈ Icc 0 K.height := ⟨h.1.2.1.le,h.1.2.2.le.trans hzH.le⟩
    have hr := (K.triangle_slices hx hs).2
    have hzr := (K.triangle_slices hx ⟨hz.le,hzH.le⟩).2
    have H : p.1 ∈ K.slice p.2 := h.1.1
    rw [(K.endpoints hs).2.2,hr] at H
    refine ⟨h.1.2,h.2,?_⟩
    change p.1 ≤ 1+(p.2/z)*(K.right z-1)
    rw [hzr]
    have hh : 1+(p.2/z)*(1+(x/K.height-1/K.height)*z-1) =
      1+(x/K.height-1/K.height)*p.2 := by field_simp; ring
    rw [hh]; exact H.2
end NormalBody

end SylvesterTriangle
