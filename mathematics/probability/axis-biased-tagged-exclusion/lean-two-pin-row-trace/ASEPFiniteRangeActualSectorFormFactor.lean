import ASEPFiniteRangeSectorRieszFactor
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeCommonCylinderGenerator (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i):
    asepFiniteRangeCommonCylinderCore→ₗ[ℂ] GlobalCloudL2:=
  (LinearMap.snd ℂ GlobalCloudL2 GlobalCloudL2).comp ((asepFiniteRangeCylinderGraph ρ D p).topologicalClosure.subtype.comp
    (asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD p hp hpos))

theorem asepFiniteRangeCommonCylinderGeneratorExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (f:asepFiniteRangeCommonCylinderCore)
    (V:Finset Site) (hV:∀B,¬B⊆V→f.1 B=0):
    asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD p hp hpos f=
      asepFiniteRangeCylinderGeneratorLp ρ D p V f.1 hV:=by
  let a:=asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD p hp hpos f
  let b:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V f.1 hV,asepFiniteRangeCylinderGeneratorLp ρ D p V f.1 hV)
  have hb:b∈asepFiniteRangeClosedGeneratorGraph ρ D p:=Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨V,f.1,hV,rfl⟩)
  have he:a.1.1=b.1:=by rw [asepFiniteRangeCommonCylinderGraphLiftFirst];apply lp.ext;rfl
  exact asepFiniteRangeClosedGraphSecondUnique ρ hρ hρ1 D hD p hp hpos a.1 b a.2 hb he

theorem asepFiniteRangeActualSectorDifferenceFactor (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p q r:Site→ℝ)
    (hp:∀i,0≤p i) (hq:∀i,0≤q i) (hr:∀i,0≤r i)
    (hpos:0<∑i∈D,p i) (hqpos:0<∑i∈D,q i) (hrpos:0<∑i∈D,r i)
    (C:ℝ) (hC:0≤C)
    (hcomp:∀u v:asepFiniteRangeCommonCylinderCore,
      ‖inner ℂ ((asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD q hq hqpos-
        asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD r hr hrpos) u) v.1‖≤
      C*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos u‖*
        ‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos v‖):
    let E:=asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos
    let G:=asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD p hp hpos
    ∃B:E→L[ℂ] E,∀u v,inner ℂ (B (G u)).1 (G v).1=
      inner ℂ ((asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD q hq hqpos-
        asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD r hr hrpos) u) v.1:=by
  intro E G
  let A:=asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos
  let L:=asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD q hq hqpos-
    asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD r hr hrpos
  obtain ⟨B,hB⟩:=asepSectorBoundedRieszOperator A L asepFiniteRangeCommonCylinderCore.subtype C hC hcomp
  have he:(LinearMap.range A).topologicalClosure=E:=asepFiniteRangeCommonCylinderEnergyDense ρ hρ hρ1 D hD p hp hpos
  let j:E→ₗ[ℂ] (LinearMap.range A).topologicalClosure:=Submodule.inclusion (le_of_eq he.symm)
  let k:(LinearMap.range A).topologicalClosure→ₗ[ℂ] E:=Submodule.inclusion (le_of_eq he)
  let J:=j.mkContinuous 1 (fun x=>by change ‖x.1‖≤1*‖x.1‖;rw [one_mul])
  let K:=k.mkContinuous 1 (fun x=>by change ‖x.1‖≤1*‖x.1‖;rw [one_mul])
  refine ⟨K.comp (B.comp J),?_⟩
  intro u v
  have h:J (G u)=⟨A u,(LinearMap.range A).le_topologicalClosure ⟨u,rfl⟩⟩:=Subtype.ext rfl
  change inner ℂ (B (J (G u))).1 (A v)=_
  rw [h]
  exact hB u v

#print axioms asepFiniteRangeCommonCylinderGeneratorExact
#print axioms asepFiniteRangeActualSectorDifferenceFactor
end
end ASEPTwoPin
