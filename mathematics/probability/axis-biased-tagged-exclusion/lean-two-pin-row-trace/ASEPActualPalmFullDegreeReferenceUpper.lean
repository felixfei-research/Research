import ASEPActualPalmDegreeReferenceFormContinuous
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmReferenceUpperConstant (p:Fin 4→ℝ):ℝ≥0∞:=
  2*(40*max (ENNReal.ofReal ((p 0+p 1)/8)) (ENNReal.ofReal ((p 2+p 3)/8))+
        4*(∑i:Fin 4,ENNReal.ofReal (p i/2)))

theorem actualPalmReferenceUpperConstantFinite (p:Fin 4→ℝ):actualPalmReferenceUpperConstant p≠⊤:=by
  unfold actualPalmReferenceUpperConstant
  apply ENNReal.mul_ne_top (by norm_num)
  apply ENNReal.add_ne_top.mpr
  constructor
  · exact ENNReal.mul_ne_top (by norm_num) (by simp)
  · apply ENNReal.mul_ne_top (by norm_num)
    exact ENNReal.sum_ne_top.mpr (fun _ _=>ENNReal.ofReal_ne_top)

theorem actualPalmClosedDegreeGraphReferenceUpper (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m:ℕ) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmDegreeGraph ρ p m).topologicalClosure):
    ENNReal.ofReal (-(inner ℂ a.1 a.2).re)≤
      actualPalmReferenceUpperConstant p*actualPalmFiniteDegreeWeightedReference m a.1:=by
  let K:Set (GlobalCloudL2×GlobalCloudL2):={a|ENNReal.ofReal (-(inner ℂ a.1 a.2).re)≤
      actualPalmReferenceUpperConstant p*actualPalmFiniteDegreeWeightedReference m a.1}
  have hclosed:IsClosed K:=isClosed_le
    (ENNReal.continuous_ofReal.comp (Complex.continuous_re.comp (continuous_fst.inner continuous_snd)).neg)
    ((ENNReal.continuous_const_mul (actualPalmReferenceUpperConstantFinite p)).comp
      ((actualPalmFiniteDegreeWeightedReferenceContinuous m).comp continuous_fst))
  have hsub:(↑(actualPalmDegreeGraph ρ p m):Set (GlobalCloudL2×GlobalCloudL2))⊆K:=by
    intro q hq
    have hqm:actualDegreeAtMost m q.1:=hq.2
    obtain ⟨V,g,hG,rfl⟩:=actualPalmCylinderGraphExactPair ρ hρ hρ1 p hp hpos q hq.1
    change ENNReal.ofReal (-(inner ℂ (actualPalmCylinderLp V g hG) (actualPalmCylinderGeneratorLp ρ p V g hG)).re)≤
      actualPalmReferenceUpperConstant p*actualPalmFiniteDegreeWeightedReference m g
    rw [actualPalmFiniteDegreeWeightedReferenceEq m g hqm]
    exact actualPalmHilbertCylinderReferenceUpper ρ hρ hρ1 p hp V g hG
  exact closure_minimal hsub hclosed (by simpa only [←Submodule.topologicalClosure_coe] using ha)

theorem actualPalmConstructedFiniteDegreeTrueReferenceUpper (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m:ℕ) (f v:GlobalCloudL2) (hf:actualDegreeAtMost m f)
    (hv:HasDerivWithinAt (fun t=>(actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).P t f) v (Ici 0) 0):
    ENNReal.ofReal (-(inner ℂ f v).re)≤
      actualPalmReferenceUpperConstant p*(∑'n:ℕ,((n+1:ℕ):ℝ≥0∞)*complexExchangeEnergy n (actualCloudDegreeRestriction f n)):=by
  let S:=actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos
  obtain ⟨a,ha,he⟩:=actualPalmDegreeGraphFirstRangeContains ρ hρ hρ1 p hp hpos m f hf
  have hc:=actualPalmDegreeGraphClosedSubset ρ p m ha
  rw [actualPalmSuppliedSemigroupCore ρ hρ.le hρ1.le p S] at hc
  have hd:HasDerivWithinAt (fun t=>S.P t a.1) a.2 (Ici 0) 0:=
    (actualPalmIntegralGeneratorGraphDerivative S.P S.contract S.identity S.semigroup S.strongContinuous a).mp hc
  rw [he] at hd
  have hve:a.2=v:=(hd.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans (hv.derivWithin (uniqueDiffWithinAt_Ici 0))
  have h:=actualPalmClosedDegreeGraphReferenceUpper ρ hρ hρ1 p hp hpos m a ha
  rw [he,hve,actualPalmFiniteDegreeWeightedReferenceEq m f hf] at h
  exact h

#print axioms actualPalmClosedDegreeGraphReferenceUpper
#print axioms actualPalmConstructedFiniteDegreeTrueReferenceUpper
end
end ASEPTwoPin
