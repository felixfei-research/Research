import ASEPFiniteRangeRealGraphProjection
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeDriftCloudReal (ρ:ℝ) (D:Finset Site) (p:Site→ℝ) (k:Fin 2):
    actualPalmRealLp (asepFiniteRangeDriftCloud ρ D p k)=asepFiniteRangeDriftCloud ρ D p k:=by
  apply lp.ext;funext B
  change actualPalmRealCoeffMap (asepFiniteRangeDriftCloud ρ D p k B)=_
  unfold asepFiniteRangeDriftCloud asepFiniteDegreeOneSource
  rw [lp.coeFn_sum,Finset.sum_apply]
  unfold actualPalmRealCoeffMap
  rw [Complex.re_sum,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [lp.single_apply,Pi.single_apply]
  split_ifs <;> simp [asepFiniteRangeDriftWeight]

def asepFiniteRangePhysicalResolventPair (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (lam:ℝ) (hlam:0<lam) (f:GlobalCloudL2):GlobalCloudL2×GlobalCloudL2:=
  (asepFiniteRangeActualResolventLinear ρ hρ hρ1 D hD p hp hpos lam hlam f).1

theorem asepFiniteRangePhysicalResolventPairSpec (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (lam:ℝ) (hlam:0<lam) (f:GlobalCloudL2):
    let a:=asepFiniteRangePhysicalResolventPair D hD ρ hρ hρ1 p hp hpos lam hlam f
    a∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure∧(lam:ℂ)•a.1-a.2=f:=
  ⟨(asepFiniteRangeActualResolventLinear ρ hρ hρ1 D hD p hp hpos lam hlam f).2,
    asepFiniteRangeActualResolventLinearExact ρ hρ hρ1 D hD p hp hpos lam hlam f⟩

theorem asepFiniteRangePhysicalResolventPairReal (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (lam:ℝ) (hlam:0<lam) (f:GlobalCloudL2)
    (hf:actualPalmRealLp f=f):
    actualPalmRealGraphPair (asepFiniteRangePhysicalResolventPair D hD ρ hρ hρ1 p hp hpos lam hlam f)=
      asepFiniteRangePhysicalResolventPair D hD ρ hρ hρ1 p hp hpos lam hlam f:=by
  let a:=asepFiniteRangePhysicalResolventPair D hD ρ hρ hρ1 p hp hpos lam hlam f
  have ha:=asepFiniteRangePhysicalResolventPairSpec D hD ρ hρ hρ1 p hp hpos lam hlam f
  change a∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure∧(lam:ℂ)•a.1-a.2=f at ha
  let u:(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure:=⟨actualPalmRealGraphPair a,asepFiniteRangeRealGraphPairClosed D hD ρ hρ hρ1 p hp hpos a ha.1⟩
  let v:(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure:=⟨a,ha.1⟩
  have he:=congrArg actualPalmRealLp ha.2
  change actualPalmRealLp ((lam:ℂ)•a.1-a.2)=actualPalmRealLp f at he
  rw [actualPalmRealLpSub,actualPalmRealLpRealSMul,hf] at he
  have hEq:actualPalmGraphResolventMap lam u.1=actualPalmGraphResolventMap lam v.1:=he.trans ha.2.symm
  have hi:= (actualPalmClosedDissipativeGraphResolventAntilipschitz lam hlam _
      (asepFiniteRangeClosedGraphDissipative ρ hρ hρ1 D hD p hp hpos)).injective
  exact congrArg Subtype.val (hi hEq)

theorem asepFiniteRangeTaggedPhysicalResolventRealCylinderApproximation (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (lam:ℝ) (hlam:0<lam) (k:Fin 2):
    ∃(V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0),
      (∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)∧
      Tendsto (fun n=>(actualPalmCylinderLp (V n) (g n) (hg n),asepFiniteRangeCylinderGeneratorLp ρ D p (V n) (g n) (hg n)))
        atTop (𝓝 (asepFiniteRangePhysicalResolventPair D hD ρ hρ hρ1 p hp hpos lam hlam (asepFiniteRangeDriftCloud ρ D p k))):=by
  let a:=asepFiniteRangePhysicalResolventPair D hD ρ hρ hρ1 p hp hpos lam hlam (asepFiniteRangeDriftCloud ρ D p k)
  obtain ⟨V,g,hg,hR,H⟩:=asepFiniteRangeRealGraphCylinderApproximation D hD ρ hρ hρ1 p hp hpos a
    (asepFiniteRangePhysicalResolventPairSpec D hD ρ hρ hρ1 p hp hpos lam hlam _).1
  rw [show actualPalmRealGraphPair a=a from asepFiniteRangePhysicalResolventPairReal D hD ρ hρ hρ1 p hp hpos lam hlam _ (asepFiniteRangeDriftCloudReal ρ D p k)] at H
  exact ⟨V,g,hg,hR,H⟩
#print axioms asepFiniteRangeDriftCloudReal
#print axioms asepFiniteRangePhysicalResolventPairSpec
#print axioms asepFiniteRangePhysicalResolventPairReal
#print axioms asepFiniteRangeTaggedPhysicalResolventRealCylinderApproximation
end
end ASEPTwoPin
