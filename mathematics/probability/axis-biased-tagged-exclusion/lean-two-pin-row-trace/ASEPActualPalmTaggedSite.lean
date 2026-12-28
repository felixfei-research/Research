import ASEPActualBulkSymmetricSpectatorLift
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 2000000

def physicalPalmSiteShift (z p:Site):Site:=
  if p=(-z.1,-z.2) then z else (p.1+z.1,p.2+z.2)

def actualPalmSqueezedSiteShift (z p:Site):Site:=
  squeezeSite (physicalPalmSiteShift z (unSqueezeSite p))

theorem actualPalmSqueezedNorthSite (p:Site):
    actualPalmSqueezedSiteShift (0,1) p=ty (successorSite p):=by
  rcases p with ⟨x,y⟩
  unfold actualPalmSqueezedSiteShift physicalPalmSiteShift unSqueezeSite squeezeSite ty successorSite onConveyor conveyorIndex conveyorSite
  dsimp
  split_ifs <;> simp_all [Prod.mk.injEq] <;> omega

theorem actualPalmSqueezedSouthSite (p:Site):
    actualPalmSqueezedSiteShift (0,-1) p=predecessorSite (tyInv p):=by
  rcases p with ⟨x,y⟩
  unfold actualPalmSqueezedSiteShift physicalPalmSiteShift unSqueezeSite squeezeSite tyInv predecessorSite onConveyor conveyorIndex conveyorSite
  dsimp
  split_ifs <;> simp_all [Prod.mk.injEq] <;> omega

theorem actualPalmSqueezedEastSite (p:Site):
    actualPalmSqueezedSiteShift (1,0) p=horizontalStep p:=by
  rcases p with ⟨x,y⟩
  by_cases hy:y=0
  · subst y
    by_cases hx:0≤x
    · have hp:¬x+1= -1:=by omega
      have hq:0<x+1+1:=by omega
      simp [actualPalmSqueezedSiteShift,physicalPalmSiteShift,unSqueezeSite,squeezeSite,horizontalStep,hx,hp,hq]
    · by_cases h:x= -1
      · subst x;norm_num [actualPalmSqueezedSiteShift,physicalPalmSiteShift,unSqueezeSite,squeezeSite,horizontalStep]
      · have hxx:¬0<x+1:=by omega
        simp [actualPalmSqueezedSiteShift,physicalPalmSiteShift,unSqueezeSite,squeezeSite,horizontalStep,hx,h,hxx]
  · simp [actualPalmSqueezedSiteShift,physicalPalmSiteShift,unSqueezeSite,squeezeSite,horizontalStep,hy]

theorem actualPalmSqueezedWestSite (p:Site):
    actualPalmSqueezedSiteShift (-1,0) p=(p.1-1,p.2):=by
  rcases p with ⟨x,y⟩
  by_cases hy:y=0
  · subst y
    by_cases hx:0≤x
    · by_cases h:x=0
      · subst x;norm_num [actualPalmSqueezedSiteShift,physicalPalmSiteShift,unSqueezeSite,squeezeSite]
      · have hp:¬x+1=1:=by omega
        have hq:0<x:=by omega
        simp [actualPalmSqueezedSiteShift,physicalPalmSiteShift,unSqueezeSite,squeezeSite,hx,hp,hq]
    · have hp:¬x=1:=by omega
      have hq:¬1<x:=by omega
      simp [actualPalmSqueezedSiteShift,physicalPalmSiteShift,unSqueezeSite,squeezeSite,hx,hp,hq] <;> omega
  · simp [actualPalmSqueezedSiteShift,physicalPalmSiteShift,unSqueezeSite,squeezeSite,hy] <;> omega

#print axioms actualPalmSqueezedNorthSite
#print axioms actualPalmSqueezedSouthSite
#print axioms actualPalmSqueezedEastSite
#print axioms actualPalmSqueezedWestSite
end
end ASEPTwoPin
