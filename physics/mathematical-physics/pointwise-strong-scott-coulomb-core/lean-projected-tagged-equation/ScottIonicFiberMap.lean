import ScottCurriedTagGraphMap

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "G" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space (k+3)))
local notation "F" => Lp (SpinSpace n s) 2 (volume:Measure (Space (k+3)))
local notation "P" => Lp (SpinSpace (n+1) s) 2 (Measure.prod (volume:Measure (Space (k+3))) (volume:Measure (Space 3)))
local notation "A" => actualFreeKinetic (H:=SpinSpace (n+1) s) (d:=(k+3)+3)
set_option maxHeartbeats 2000000

def ionicFiberProjection (idx:Fin (k+3)≃Fin n×Fin 3):F→L[ℂ] fermionicSector (s:=s) idx:=
  (characterAverage (electronExchange (s:=s) idx) electronSign).codRestrict (fermionicSector (s:=s) idx)
    (fermionic_projection idx)

theorem ionic_fiber_projection_fixes (idx:Fin (k+3)≃Fin n×Fin 3)(v:fermionicSector (s:=s) idx):
    ionicFiberProjection idx (v:F)=v:=by
  apply Subtype.ext
  exact character_average_fixes _ _ electron_sign_square v

/-- The actual spin extraction followed by the continuous orthogonal
projection to the physical ionic Hilbert space. On the verified
fermionic fibres this projection acts as the identity. -/
def spinIonicFiberMap (idx:Fin (k+3)≃Fin n×Fin 3)(t:Fin s):
    G→L[ℂ] fermionicSector (s:=s) idx:=
  (ionicFiberProjection idx).comp ((spinTagSelect (n:=n) t).compLpL 2 volume)

def curriedIonicFieldMap (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)(idx:Fin (k+3)≃Fin n×Fin 3)(t:Fin s):
    L→L[ℂ] Lp (fermionicSector (s:=s) idx) 2 (volume:Measure (Space 3)):=
  ((spinIonicFiberMap idx t).compLpL 2 volume).comp
    (physicalTaggedCurry (H:=SpinSpace (n+1) s) e).toContinuousLinearMap

theorem curried_ionic_field_ae (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)(idx:Fin (k+3)≃Fin n×Fin 3)(t:Fin s)(u:L):
    curriedIonicFieldMap e idx t u=ᵐ[volume]
      (fun x=>spinIonicFiberMap idx t (productFiberLp (physicalCoordinateUnitary e u) x)):=by
  have h0:=(spinIonicFiberMap idx t).coeFn_compLpL (physicalCurryIsometry e (physicalCoordinateUnitary e u))
  have h1:=physical_curry_ae e (physicalCoordinateUnitary e u)
  filter_upwards [h0,h1] with x h0 h1
  change (curriedIonicFieldMap e idx t u) x=_
  change curriedIonicFieldMap e idx t u x=spinIonicFiberMap idx t (physicalCurryIsometry e (physicalCoordinateUnitary e u) x) at h0
  rw [h0,h1]


end
end ScottKinetic
#print axioms ScottKinetic.ionic_fiber_projection_fixes
#print axioms ScottKinetic.curried_ionic_field_ae
