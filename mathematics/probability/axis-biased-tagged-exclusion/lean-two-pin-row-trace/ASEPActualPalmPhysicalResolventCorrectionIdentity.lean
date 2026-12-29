import ASEPActualPalmResidualUniformResolventStability
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmClosedGraphResolventExists (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ) (hlam:0<lam) (f:GlobalCloudL2):
    ∃a:GlobalCloudL2×GlobalCloudL2,a∈(actualPalmCylinderGraph ρ p).topologicalClosure∧
      (lam:ℂ) • a.1-a.2=f:=by
  let S:=actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos
  obtain ⟨u,v,hD,hEq,_,_⟩:=actualPalmConstructedResolventPair ρ hρ hρ1 p hp hpos lam hlam f
  refine ⟨(u,v),?_,hEq⟩
  rw [actualPalmSuppliedSemigroupCore ρ hρ.le hρ1.le p S]
  exact (actualPalmIntegralGeneratorGraphDerivative S.P S.contract S.identity S.semigroup S.strongContinuous _).mpr hD

def actualPalmPhysicalResolventPair (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ) (hlam:0<lam) (f:GlobalCloudL2):GlobalCloudL2×GlobalCloudL2:=
  (actualPalmClosedGraphResolventExists ρ hρ hρ1 p hp hpos lam hlam f).choose

theorem actualPalmPhysicalResolventPairSpec (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ) (hlam:0<lam) (f:GlobalCloudL2):
    let a:=actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam hlam f
    a∈(actualPalmCylinderGraph ρ p).topologicalClosure∧(lam:ℂ) • a.1-a.2=f:=
  (actualPalmClosedGraphResolventExists ρ hρ hρ1 p hp hpos lam hlam f).choose_spec

theorem actualPalmPhysicalResolventPairUnique (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ) (hlam:0<lam) (a b:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (hb:b∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (he:(lam:ℂ) • a.1-a.2=(lam:ℂ) • b.1-b.2):a=b:=by
  have hsub:(a-b)∈(actualPalmCylinderGraph ρ p).topologicalClosure:=Submodule.sub_mem _ ha hb
  have hz:actualPalmGraphResolventMap lam (a-b)=0:=by
    rw [map_sub,actualPalmGraphResolventMap_apply,actualPalmGraphResolventMap_apply,he,sub_self]
  have hn:=actualPalmDissipativeGraphNormCoercivity lam hlam (a-b)
    (actualPalmClosedGraphNonpositive ρ hρ hρ1 p hp hpos (a-b) hsub)
  rw [hz,norm_zero,mul_zero] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))

theorem actualPalmPhysicalResolventPairSub (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ) (hlam:0<lam) (f g:GlobalCloudL2):
    actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam hlam (f-g)=
      actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam hlam f-
      actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam hlam g:=by
  let R:=actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam hlam
  have hf:=actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos lam hlam f
  have hg:=actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos lam hlam g
  have hfg:=actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos lam hlam (f-g)
  apply actualPalmPhysicalResolventPairUnique ρ hρ hρ1 p hp hpos lam hlam (R (f-g)) (R f-R g) hfg.1 (Submodule.sub_mem _ hf.1 hg.1)
  rw [hfg.2]
  change f-g=(lam:ℂ) • ((R f).1-(R g).1)-((R f).2-(R g).2)
  calc
    _=((lam:ℂ) • (R f).1-(R f).2)-((lam:ℂ) • (R g).1-(R g).2):=congrArg₂ (·-·) hf.2.symm hg.2.symm
    _=_:=by rw [smul_sub];abel

theorem actualPalmTaggedCorrectorGraphPair (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ) (k:Fin 2):
    (actualPalmTaggedCorrectorCloudAllMass lam ρ p k,actualPalmTaggedCorrectorGenerator ρ hρ hρ1 p hp hpos lam k)∈
      (actualPalmCylinderGraph ρ p).topologicalClosure:=by
  let S:=actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos
  rw [actualPalmSuppliedSemigroupCore ρ hρ.le hρ1.le p S]
  exact (actualPalmIntegralGeneratorGraphDerivative S.P S.contract S.identity S.semigroup S.strongContinuous _).mpr
    (actualPalmTaggedCorrectorGeneratorSpec ρ hρ hρ1 p hp hpos lam k).1

theorem actualPalmPhysicalDriftResolventSplit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ) (hlam:0<lam) (k:Fin 2):
    actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam hlam (actualPalmTaggedDriftCloud ρ p k)=
      (actualPalmTaggedCorrectorCloudAllMass lam ρ p k,actualPalmTaggedCorrectorGenerator ρ hρ hρ1 p hp hpos lam k)+
        actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam hlam (actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lam k):=by
  let R:=actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam hlam
  let c:GlobalCloudL2×GlobalCloudL2:=(actualPalmTaggedCorrectorCloudAllMass lam ρ p k,actualPalmTaggedCorrectorGenerator ρ hρ hρ1 p hp hpos lam k)
  let b:=actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lam k
  let f:=actualPalmTaggedDriftCloud ρ p k
  have hR:=actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos lam hlam b
  have hf:=actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos lam hlam f
  have hc:=actualPalmTaggedCorrectorGraphPair ρ hρ hρ1 p hp hpos lam k
  have hEq:=actualPalmTaggedResidualEquation ρ hρ hρ1 p hp hpos lam hlam k
  apply actualPalmPhysicalResolventPairUnique ρ hρ hρ1 p hp hpos lam hlam (R f) (c+R b) hf.1 (Submodule.add_mem _ hc hR.1)
  rw [hf.2]
  change f=(lam:ℂ) • (c.1+(R b).1)-(c.2+(R b).2)
  have hh:f+c.2=(lam:ℂ) • c.1+b:=hEq
  calc
    _=(lam:ℂ) • c.1+b-c.2:=by rw [←hh,add_sub_cancel_right]
    _=(lam:ℂ) • c.1-c.2+b:=by abel
    _=(lam:ℂ) • c.1-c.2+((lam:ℂ) • (R b).1-(R b).2):=congrArg (fun x=>(lam:ℂ) • c.1-c.2+x) hR.2.symm
    _=_:=by rw [smul_add];abel

#print axioms actualPalmClosedGraphResolventExists
#print axioms actualPalmPhysicalResolventPairUnique
#print axioms actualPalmPhysicalResolventPairSub
#print axioms actualPalmTaggedCorrectorGraphPair
#print axioms actualPalmPhysicalDriftResolventSplit
end
end ASEPTwoPin
