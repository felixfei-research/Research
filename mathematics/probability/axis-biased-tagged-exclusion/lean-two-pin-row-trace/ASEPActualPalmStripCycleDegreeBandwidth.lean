import ASEPActualPalmSameDegreeSkewRemainderGlobal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPureSkewConnectorDegreeBound (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a b:Site) (m:ℕ)
    (f:GlobalCloudL2) (hf:actualDegreeAtMost m f):
    actualDegreeAtMost (m+1) (actualPureSkewConnectorLp ρ hρ hρ1 a b f):=by
  intro B hB
  rw [actualPureSkewConnectorLpCoe,actualPureSkewConnector,
    actualVacancyBlockDegreeBound ρ b m _ (actualCloudPermutationDegreeBound m _ f hf) B hB,
    actualVacancyBlockDegreeBound ρ a m _ (actualCloudPermutationDegreeBound m _ f hf) B hB,sub_self]

theorem actualStripCyclePairFarDegreeZero (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (n k:ℕ) (f g:GlobalCloudL2)
    (hf:∀B,B.card≠n→f B=0) (hg:∀B,B.card≠k→g B=0)
    (hfar:n+1<k∨k+1<n):actualStripCyclePair ρ hρ hρ1 g f=0:=by
  have hF:actualDegreeAtMost n f:=fun B hB=>hf B (by omega)
  have hG:actualDegreeAtMost k g:=fun B hB=>hg B (by omega)
  have hL(u w:GlobalCloudL2)(r s:ℕ)(hr:∀B,B.card≠r→u B=0)(hs:actualDegreeAtMost s w)(h:s+1<r):
      ∀a b,inner ℂ u (actualPureSkewConnectorLp ρ hρ hρ1 a b w)=0:=fun a b=>
    actualHomogeneousInnerLowerDegreeZero r (s+1) h _ _ hr (actualPureSkewConnectorDegreeBound ρ hρ hρ1 a b s w hs)
  have hzero(u w:GlobalCloudL2)(r s:ℕ)(hr:∀B,B.card≠r→u B=0)(hs:actualDegreeAtMost s w)(h:s+1<r):
      actualStripCyclePair ρ hρ hρ1 u w=0:=by
    unfold actualStripCyclePair actualStripLowerCycleLp actualStripUpperCycleLp actualStripPlaquetteCycleLp actualStripEndpointCycleLp actualTriangleSkewLp actualPlaquetteSkewLp
    simp only [inner_add_right,hL u w r s hr hs h,add_zero,sub_zero,tsum_zero]
  rcases hfar with h|h
  · exact hzero g f k n hg hF h
  · rw [actualStripCyclePairConj ρ hρ hρ1 g f (actualPalmGlobalReferenceFiniteDegreeFinite k g hG) (actualPalmGlobalReferenceFiniteDegreeFinite n f hF),
      hzero f g n k hf hG h]
    simp

theorem actualPalmClosedGraphEmptyCoeffZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):a.2 ∅=0:=by
  let K:Set (GlobalCloudL2×GlobalCloudL2):={a|a.2 ∅=0}
  have hclosed:IsClosed K:=isClosed_eq ((actualPalmL2CoeffEval ∅).continuous.comp continuous_snd) continuous_const
  have hsub:(↑(actualPalmCylinderGraph ρ p):Set (GlobalCloudL2×GlobalCloudL2))⊆K:=by
    intro q hq
    obtain ⟨V,g,hG,rfl⟩:=actualPalmCylinderGraphExactPair ρ hρ hρ1 p hp hpos q hq
    exact actualPalmGeneratorEmptyCoeffZero ρ hρ hρ1 p V g hG
  exact closure_minimal hsub hclosed (by simpa only [←Submodule.topologicalClosure_coe] using ha)

theorem actualPalmConstantGraphSecondZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m:ℕ) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmDegreeGraph ρ p m).topologicalClosure) (hA:∀B,B.card≠0→a.1 B=0):a.2=0:=by
  let e:=actualPalmCylinderLp ∅ actualPalmUnitCoeff actualPalmUnitCoeffSupport
  have he:actualPalmCylinderGenerator ρ p ∅ actualPalmUnitCoeff=0:=by
    have hh:=actualPalmReflectedGeneratorUnitZero ρ hρ hρ1 (actualPalmReflectRate p)
    rw [actualPalmReflectedGeneratorRate,show actualPalmReflectRate (actualPalmReflectRate p)=p from by funext i;fin_cases i <;> rfl] at hh
    exact hh
  have heG:actualPalmCylinderGeneratorLp ρ p ∅ actualPalmUnitCoeff actualPalmUnitCoeffSupport=0:=by
    apply lp.ext;funext B
    change actualPalmCylinderGenerator ρ p ∅ actualPalmUnitCoeff B=0
    rw [he];rfl
  have heGraph:(e,(0:GlobalCloudL2))∈actualPalmDegreeGraph ρ p m:=by
    constructor
    · rw [←heG]
      exact Submodule.subset_span ⟨∅,actualPalmUnitCoeff,actualPalmUnitCoeffSupport,rfl⟩
    · intro B hB;change actualPalmUnitCoeff B=0
      simp [actualPalmUnitCoeff,show B≠∅ by intro h;subst B;simp at hB]
  have h1:a.1=(a.1 ∅) • e:=by
    apply lp.ext;funext B
    change a.1 B=a.1 ∅*actualPalmUnitCoeff B
    by_cases hB:B=∅
    · subst B;simp [actualPalmUnitCoeff]
    · rw [hA B (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hB))]
      simp [actualPalmUnitCoeff,hB]
  have hE:((a.1 ∅) • (e,(0:GlobalCloudL2)))∈(actualPalmDegreeGraph ρ p m).topologicalClosure:=
    Submodule.smul_mem _ _ ((actualPalmDegreeGraph ρ p m).le_topologicalClosure heGraph)
  exact (actualPalmDegreeGraphSecondUnique ρ hρ hρ1 p hp hpos m a _ ha hE h1).trans (smul_zero _)

theorem actualPalmGraphSkewPairConstantZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m:ℕ) (a b:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmDegreeGraph ρ p m).topologicalClosure)
    (hb:b∈(actualPalmDegreeGraph ρ p m).topologicalClosure) (hA:∀B,B.card≠0→a.1 B=0):
    actualPalmGraphSkewPair a b=0:=by
  unfold actualPalmGraphSkewPair
  rw [actualPalmConstantGraphSecondZero ρ hρ hρ1 p hp hpos m a ha hA,inner_zero_left,sub_zero]
  have hB:=actualPalmClosedGraphEmptyCoeffZero ρ hρ hρ1 p hp hpos b (actualPalmDegreeGraphClosedSubset ρ p m hb)
  have he:inner ℂ a.1 b.2=0:=by
    rw [lp.inner_eq_tsum]
    have h:∀B:Finset Site,inner ℂ (a.1 B) (b.2 B)=0:=by
      intro B;by_cases hB0:B=∅
      · subst B;rw [hB,inner_zero_right]
      · rw [hA B (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hB0)),inner_zero_left]
    simp_rw [h,tsum_zero]
  rw [he,zero_div]

#print axioms actualPureSkewConnectorDegreeBound
#print axioms actualStripCyclePairFarDegreeZero
#print axioms actualPalmClosedGraphEmptyCoeffZero
#print axioms actualPalmConstantGraphSecondZero
#print axioms actualPalmGraphSkewPairConstantZero
end
end ASEPTwoPin
