import SylvesterTriangleEquality
import SylvesterStrict
import SylvesterOriginalFrame

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace SylvesterTriangle

def triangleBasedOn (K : Set Plane) (A B : Plane) : Prop :=
  ∃ P : Plane, K = convexHull ℝ ({A,B,P} : Set Plane)

theorem triangleBasedOn_image_iff (K : Set Plane) (A B : Plane) (e : Plane ≃ᵃ[ℝ] Plane) :
    triangleBasedOn (e '' K) (e A) (e B) ↔ triangleBasedOn K A B := by
  constructor
  · rintro ⟨P,hP⟩
    have hx := congrArg (fun S : Set Plane => e.symm '' S) hP
    change e.symm '' (e '' K) = e.symm '' convexHull ℝ ({e A,e B,P} : Set Plane) at hx
    rw [image_image] at hx
    have Id : (fun p : Plane => e.symm (e p)) = id := by funext p; simp
    rw [Id,image_id] at hx
    change K = e.symm.toAffineMap '' convexHull ℝ ({e A,e B,P} : Set Plane) at hx
    rw [e.symm.toAffineMap.image_convexHull] at hx
    change K = convexHull ℝ (e.symm '' ({e A,e B,P} : Set Plane)) at hx
    rw [image_insert_eq,image_insert_eq,image_singleton,AffineEquiv.symm_apply_apply,AffineEquiv.symm_apply_apply] at hx
    exact ⟨e.symm P,hx⟩
  · rintro ⟨P,rfl⟩
    refine ⟨e P,?_⟩
    change e.toAffineMap '' convexHull ℝ ({A,B,P} : Set Plane) = _
    rw [e.toAffineMap.image_convexHull]
    change convexHull ℝ (e '' ({A,B,P} : Set Plane)) = _
    rw [image_insert_eq,image_insert_eq,image_singleton]

theorem original_flat_floor_sharp (K : Set Plane) (A B : Plane) (s : ℝ) (hAB : A ≠ B) (hs : s ≠ 0)
    (hK : IsCompact K) (hconv : Convex ℝ K) (hvol : volume K ≠ 0)
    (hFloor : originalFloorBody K A B s) :
      (∀ m, t m ≤ successProbability m K A B) ∧
      (∀ m ≥ 2, (successProbability m K A B = t m ↔ triangleBasedOn K A B)) := by
  refine ⟨original_flat_floor_lower K A B s hAB hs hK hconv hvol hFloor, ?_⟩
  obtain ⟨N,e,hN,hA,hB,h⟩ := original_body_normalize K A B s hAB hs hK hconv hvol hFloor
  have hy := triangleBasedOn_image_iff K A B e
  rw [← hN,hA,hB] at hy
  have ht : N.isTriangle ↔ triangleBasedOn K A B :=
    ⟨fun ⟨x,hx⟩ => hy.mp ⟨(x,N.height),hx⟩,fun h =>
      let ⟨p,hp⟩ := hy.mpr h
      N.triangle_of_three p hp⟩
  intro m hm
  rw [h m,← ht]
  exact ⟨fun h_eq => by
    by_contra! hh
    have hlt := normalized_flat_floor_strict N hm hh
    rw [h_eq] at hlt
    exact lt_irrefl _ hlt,
    fun ht => normalized_triangle_probability m N ht⟩

end SylvesterTriangle
#print axioms SylvesterTriangle.original_flat_floor_sharp
#print axioms SylvesterTriangle.original_flat_floor_lower
#print axioms SylvesterTriangle.normalized_flat_floor_strict
#print axioms SylvesterTriangle.normalized_triangle_probability
#print axioms SylvesterTriangle.actual_highest_recurrence_iid
