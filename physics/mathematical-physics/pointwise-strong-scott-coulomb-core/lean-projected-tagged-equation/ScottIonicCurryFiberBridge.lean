import ScottIonicFiberMap

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "G" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space (k+3)))
local notation "F" => Lp (SpinSpace n s) 2 (volume:Measure (Space (k+3)))
local notation "P" => Lp (SpinSpace (n+1) s) 2 (Measure.prod (volume:Measure (Space (k+3))) (volume:Measure (Space 3)))
set_option maxHeartbeats 900000

/-- Coefficient extraction from the actual curried spectator fibre,
with no projection loss on a physically antisymmetric coefficient. -/
theorem spin_ionic_fiber_map_matches (idx:Fin (k+3)≃Fin n×Fin 3)(t:Fin s)
    (U:P)(x:Space 3)(hU:MemLp (fun y=>U (y,x)) 2 volume)
    (hS:MemLp (fun y=>spinTagSelect t (U (y,x))) 2 volume)
    (v:fermionicSector (s:=s) idx)(hv:(v:F)=hS.toLp _):
    spinIonicFiberMap idx t (productFiberLp U x)=v:=by
  let S:=spinTagSelect (n:=n) t
  let q:G:=productFiberLp U x
  let P':F→L[ℂ] fermionicSector (s:=s) idx:=ionicFiberProjection idx
  have h0:q=hU.toLp _:=product_fiber_eq_toLp U x hU
  have h1:S.compLpL 2 volume (hU.toLp _)=hS.toLp _:=coefficient_comp_toLp S hU
  have h2:S.compLpL 2 volume q=(v:F):=
    (congrArg (S.compLpL 2 volume) h0).trans (h1.trans hv.symm)
  change P' (S.compLpL 2 volume q)=v
  exact (congrArg P' h2).trans (ionic_fiber_projection_fixes idx v)

end
end ScottKinetic
#print axioms ScottKinetic.spin_ionic_fiber_map_matches
