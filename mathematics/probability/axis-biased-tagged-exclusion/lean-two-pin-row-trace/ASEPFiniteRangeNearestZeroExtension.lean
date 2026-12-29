import ASEPFiniteRangeActualKVSeqStep
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

theorem asepFiniteRangeCylinderZeroExtension (ρ:ℝ) (D E:Finset Site) (hDE:D⊆E)
    (p:Site→ℝ) (hp:∀z∈E,z∉D→p z=0) (V:Finset Site) (g:Finset Site→ℂ):
    asepFiniteRangeCylinderGenerator ρ E p V g=asepFiniteRangeCylinderGenerator ρ D p V g:=by
  funext B
  unfold asepFiniteRangeCylinderGenerator
  symm
  apply Finset.sum_subset hDE
  intro z hz h
  rw [hp z hz h]
  simp

theorem asepFiniteRangeCylinderGraphZeroExtension (ρ:ℝ) (D E:Finset Site) (hDE:D⊆E)
    (p:Site→ℝ) (hp:∀z∈E,z∉D→p z=0):
    asepFiniteRangeCylinderGraph ρ E p=asepFiniteRangeCylinderGraph ρ D p:=by
  have he:∀(V:Finset Site)(g:Finset Site→ℂ)(hG:∀B,¬B⊆V→g B=0),
      asepFiniteRangeCylinderGeneratorLp ρ E p V g hG=asepFiniteRangeCylinderGeneratorLp ρ D p V g hG:=by
    intro V g hG
    apply lp.ext
    funext B
    exact congrFun (asepFiniteRangeCylinderZeroExtension ρ D E hDE p hp V g) B
  unfold asepFiniteRangeCylinderGraph
  congr 1
  ext u
  simp only [Set.mem_setOf_eq,he]

theorem asepFiniteRangeNearestZeroExtensionGraph (ρ:ℝ) (D:Finset Site) (hD:asepFiniteRangeUnitSupport⊆D)
    (p:Site→ℝ) (hp:∀z∈D,z∉asepFiniteRangeUnitSupport→p z=0):
    asepFiniteRangeCylinderGraph ρ D p=actualPalmCylinderGraph ρ (fun i=>p (asepFiniteRangeDirection i)):=by
  rw [asepFiniteRangeCylinderGraphZeroExtension ρ _ _ hD p hp,asepFiniteRangeNearestCylinderGraphExact]

#print axioms asepFiniteRangeCylinderZeroExtension
#print axioms asepFiniteRangeCylinderGraphZeroExtension
#print axioms asepFiniteRangeNearestZeroExtensionGraph
end
end ASEPTwoPin
