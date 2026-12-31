import SteklovRectangleCartesian
import SteklovActualRectangleGeometry
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace SharpSteklov
set_option maxHeartbeats 2000000

theorem steklov_physical_rect_mem (a b : ℝ) (z : Plane) :
    z∈steklovPhysicalRect a b ↔ euclideanX z∈Icc 0 a ∧ euclideanY z∈Icc 0 b := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    simpa only [steklov_cartesian_homeo_apply,planeCart_x,planeCart_y] using hp
  · intro h
    exact ⟨(euclideanX z,euclideanY z),h,planeCart_reconstruct z⟩

theorem steklov_rectangle_translate_coords (x y u v : ℝ) :
    planeCart x y-planeCart u v=planeCart (x-u) (y-v) := by
  apply (WithLp.equiv 2 (Fin 2→ℝ)).injective
  funext i
  fin_cases i <;> simp [planeCart,PiLp.toLp_apply,PiLp.sub_apply]

theorem steklov_normalized_rectangle_affine {a h : ℝ} (ha : 0<a) (hh : 0<h) :
    (physicalNormalizedRectangle a h ha hh).carrier =
      steklovAffineHomeo (physicalRectangleDiameter a h)⁻¹ (inv_ne_zero (physicalRectangleDiameter_positive ha).ne')
        (actualCollarFrame (h/a)) 0 '' steklovPhysicalRect (2*a) (2*h) := by
  let D:=physicalRectangleDiameter a h
  let U:=actualCollarFrame (h/a)
  change physicalRectangleNormalize a h ha '' physicalCenteredRectangle a h=_
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    let w:=p-planeCart (-a) (-h)
    have hw : w∈steklovPhysicalRect (2*a) (2*h) := by
      rw [steklov_physical_rect_mem]
      have e : w=planeCart (euclideanX p+a) (euclideanY p+h) := by
        unfold w
        conv_lhs => rw [←planeCart_reconstruct p,steklov_rectangle_translate_coords]
        congr 1 <;> ring
      rw [e,planeCart_x,planeCart_y]
      change euclideanX p ∈ Icc (-a) a ∧ euclideanY p ∈ Icc (-h) h at hp
      exact ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩⟩
    refine ⟨w,hw,?_⟩
    rw [steklov_affine_homeo_apply]
    change D⁻¹ • U w +0=D⁻¹ • U w
    simp
  · rintro ⟨w,hw,rfl⟩
    have hw' := (steklov_physical_rect_mem (2*a) (2*h) w).mp hw
    let p:=planeCart (euclideanX w-a) (euclideanY w-h)
    have hp : p∈physicalCenteredRectangle a h := by
      change euclideanX p∈Icc (-a) a ∧ euclideanY p∈Icc (-h) h
      unfold p
      rw [planeCart_x,planeCart_y]
      exact ⟨⟨by linarith [hw'.1.1],by linarith [hw'.1.2]⟩,⟨by linarith [hw'.2.1],by linarith [hw'.2.2]⟩⟩
    refine ⟨p,hp,?_⟩
    rw [steklov_affine_homeo_apply]
    change D⁻¹ • U (p-planeCart (-a) (-h))=D⁻¹ • U w+0
    have e : p-planeCart (-a) (-h)=w := by
      unfold p
      rw [steklov_rectangle_translate_coords,show euclideanX w-a-(-a)=euclideanX w by ring,
        show euclideanY w-h-(-h)=euclideanY w by ring,planeCart_reconstruct]
    rw [e,add_zero]
#print axioms steklov_normalized_rectangle_affine
end SharpSteklov
