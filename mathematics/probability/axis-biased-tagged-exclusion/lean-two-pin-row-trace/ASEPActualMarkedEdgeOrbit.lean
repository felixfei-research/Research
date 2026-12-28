import ASEPActualMarkedGradientProjection
open Finset BigOperators ENNReal MeasureTheory Set
namespace ASEPTwoPin
noncomputable section

abbrev MarkedEdge := (Site×Site)×Finset Site
def markedEdgeShift (k:ℤ) (e:MarkedEdge):MarkedEdge :=
  ((verticalShiftSite k e.1.1,verticalShiftSite k e.1.2),verticalShiftCloud k e.2)

theorem markedEdgeShift_add (j k:ℤ) (e:MarkedEdge):
    markedEdgeShift j (markedEdgeShift k e)=markedEdgeShift (k+j) e:=by
  simp [markedEdgeShift,verticalShiftSite,add_assoc,verticalShiftCloud_add]

theorem markedEdgeShift_zero (e:MarkedEdge):markedEdgeShift 0 e=e:=by
  simp [markedEdgeShift,verticalShiftSite,verticalShiftCloud_zero]

def BaseMarkedEdge := {e:MarkedEdge // e.1.1.2=0}
def markedBase (e:MarkedEdge):BaseMarkedEdge :=
  ⟨markedEdgeShift (-e.1.1.2) e,by simp [markedEdgeShift,verticalShiftSite]⟩

def markedCoords (e:MarkedEdge):BaseMarkedEdge×ℤ := (markedBase e,e.1.1.2)
def markedAssemble (q:BaseMarkedEdge×ℤ):MarkedEdge := markedEdgeShift q.2 q.1.val

theorem markedAssemble_coords (e:MarkedEdge):markedAssemble (markedCoords e)=e:=by
  change markedEdgeShift e.1.1.2 (markedEdgeShift (-e.1.1.2) e)=e
  rw [markedEdgeShift_add,neg_add_cancel,markedEdgeShift_zero]

theorem markedCoords_assemble (q:BaseMarkedEdge×ℤ):markedCoords (markedAssemble q)=q:=by
  rcases q with ⟨e,k⟩
  have he:(markedEdgeShift k e.val).1.1.2=k:=by simp [markedEdgeShift,verticalShiftSite,e.property]
  apply Prod.ext
  · apply Subtype.ext
    change markedEdgeShift (-(markedEdgeShift k e.val).1.1.2) (markedEdgeShift k e.val)=e.val
    rw [he,markedEdgeShift_add,add_neg_cancel,markedEdgeShift_zero]
  · exact he

def actualMarkedEdgeOrbitEquiv : MarkedEdge≃BaseMarkedEdge×ℤ :=
  ⟨markedCoords,markedAssemble,markedAssemble_coords,markedCoords_assemble⟩

theorem actualMarkedEdgeOrbitTsum (f:MarkedEdge→ℝ≥0∞):
    (∑' e,f e)=∑' A:BaseMarkedEdge,∑' k:ℤ,f (markedEdgeShift k A.val):=by
  trans ∑' q:BaseMarkedEdge×ℤ, f (markedEdgeShift q.2 q.1.val)
  · exact (actualMarkedEdgeOrbitEquiv.symm.tsum_eq f).symm
  · exact ENNReal.tsum_prod (f:=fun (A:BaseMarkedEdge) (k:ℤ)=>f (markedEdgeShift k A.val))

theorem neighbor_verticalShift (k:ℤ) (x y:Site):
    neighbor (verticalShiftSite k x) (verticalShiftSite k y)↔neighbor x y:=by
  rcases x with ⟨a,b⟩;rcases y with ⟨c,d⟩
  unfold neighbor verticalShiftSite
  simp only [add_sub_add_right_eq_sub,show (b+k=d+k)↔b=d by omega]

theorem baseRowShift (A:BaseMarkedEdge) (k:ℤ)
    (h:rowBond (markedEdgeShift k A.val).1.1 (markedEdgeShift k A.val).1.2):
    k∈({-1,0}:Finset ℤ):=by
  have he: (markedEdgeShift k A.val).1.1.2=k:=by simp [markedEdgeShift,verticalShiftSite,A.property]
  have hh:=h.2.1
  rw [he] at hh
  simpa using hh

#print axioms actualMarkedEdgeOrbitEquiv
#print axioms actualMarkedEdgeOrbitTsum
#print axioms baseRowShift
end
end ASEPTwoPin
