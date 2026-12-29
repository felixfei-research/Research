import ASEPActualPalmRealLpProjection
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

def actualPalmRealGraphPair (q:GlobalCloudL2×GlobalCloudL2):GlobalCloudL2×GlobalCloudL2:=
  (actualPalmRealLp q.1,actualPalmRealLp q.2)

theorem actualPalmRealGraphPairLipschitz:LipschitzWith 1 actualPalmRealGraphPair:=by
  apply LipschitzWith.of_dist_le_mul
  intro q r
  rw [NNReal.coe_one,one_mul,Prod.dist_eq,Prod.dist_eq]
  apply max_le_max
  · simpa [actualPalmRealGraphPair,dist_eq_norm,←actualPalmRealLpSub] using actualPalmRealLpNormLE (q.1-r.1)
  · simpa [actualPalmRealGraphPair,dist_eq_norm,←actualPalmRealLpSub] using actualPalmRealLpNormLE (q.2-r.2)

theorem actualPalmRealGraphPairCylinder (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (q:GlobalCloudL2×GlobalCloudL2) (hq:q∈actualPalmCylinderGraph ρ p):
    actualPalmRealGraphPair q∈actualPalmCylinderGraph ρ p:=by
  obtain ⟨V,g,hg,he⟩:=actualPalmCylinderGraphExactPair ρ hρ hρ1 p hp hpos q hq
  rw [he]
  unfold actualPalmRealGraphPair
  dsimp only
  rw [actualPalmRealLpCylinder V g hg,actualPalmRealLpCylinderGenerator ρ hρ hρ1 p V g hg]
  exact Submodule.subset_span ⟨V,actualPalmRealCoeffMap∘g,actualPalmCylinderRealCoeffSupport V g hg,rfl⟩

theorem actualPalmRealGraphPairClosed (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (q:GlobalCloudL2×GlobalCloudL2)
    (hq:q∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    actualPalmRealGraphPair q∈(actualPalmCylinderGraph ρ p).topologicalClosure:=by
  change actualPalmRealGraphPair q∈closure (actualPalmCylinderGraph ρ p:Set _)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨r,hr,hd⟩:=Metric.mem_closure_iff.mp (show q∈closure (actualPalmCylinderGraph ρ p:Set _) from hq) ε hε
  refine ⟨actualPalmRealGraphPair r,actualPalmRealGraphPairCylinder ρ hρ hρ1 p hp hpos r hr,?_⟩
  have H:dist (actualPalmRealGraphPair q) (actualPalmRealGraphPair r)≤dist q r:=by simpa using (actualPalmRealGraphPairLipschitz.dist_le_mul q r)
  exact H.trans_lt hd

theorem actualPalmRealCoeffMapVacancy (ρ:ℝ) (a:Site) (g:Finset Site→ℂ) (B:Finset Site):
    actualVacancyBlock ρ a (actualPalmRealCoeffMap∘g) B=actualPalmRealCoeffMap (actualVacancyBlock ρ a g B):=by
  simp only [actualVacancyBlockToggle,actualVacancyDiagonal]
  split_ifs <;> simp [actualPalmRealCoeffMap,Function.comp_apply,Complex.mul_re,Complex.sub_re]

theorem actualPalmRealCoeffMapOccupied (ρ:ℝ) (a:Site) (g:Finset Site→ℂ):
    actualOccupiedBlock ρ a (actualPalmRealCoeffMap∘g)=actualPalmRealCoeffMap∘actualOccupiedBlock ρ a g:=by
  funext B
  unfold actualOccupiedBlock
  rw [actualPalmRealCoeffMapVacancy]
  simp [actualPalmRealCoeffMap,Complex.sub_re]

theorem actualPalmRealCoeffMapArrow (ρ:ℝ) (p:Fin 4→ℝ) (g:Finset Site→ℂ) (e:ActualPalmArrowIndex):
    actualPalmArrowGradientCoeff ρ p (actualPalmRealCoeffMap∘g) e=actualPalmRealCoeffMap (actualPalmArrowGradientCoeff ρ p g e):=by
  rcases e with ⟨i,m,B⟩
  unfold actualPalmArrowGradientCoeff
  cases m with
  | inl x=>
    dsimp only
    unfold actualPalmBulkSiteOperator
    split_ifs
    · simp [actualPalmRealCoeffMap]
    · unfold actualBulkDirectedMarkOperator actualBulkDirectedRateBlock
      have he:(fun C=>actualCloudPermutation (Equiv.swap (squeezeSite x) (squeezeSite (x+actualPalmDirection (actualNearestTagKind i)))) (actualPalmRealCoeffMap∘g) C-(actualPalmRealCoeffMap∘g) C)=
          actualPalmRealCoeffMap∘(fun C=>actualCloudPermutation (Equiv.swap (squeezeSite x) (squeezeSite (x+actualPalmDirection (actualNearestTagKind i)))) g C-g C):=by
        funext C;simp [actualCloudPermutation,actualPalmRealCoeffMap,Complex.sub_re]
      rw [he,show actualVacancyBlock ρ (squeezeSite (x+actualPalmDirection (actualNearestTagKind i))) (actualPalmRealCoeffMap∘_) = actualPalmRealCoeffMap∘actualVacancyBlock ρ (squeezeSite (x+actualPalmDirection (actualNearestTagKind i))) _ from funext (actualPalmRealCoeffMapVacancy ρ _ _),actualPalmRealCoeffMapOccupied]
      simp [actualPalmRealCoeffMap,Complex.mul_re]
  | inr u=>
    dsimp only
    unfold actualPalmTaggedMarkOperator
    have he:actualPalmTaggedDifference (actualNearestTagKind i) (actualPalmRealCoeffMap∘g)=actualPalmRealCoeffMap∘actualPalmTaggedDifference (actualNearestTagKind i) g:=by
      funext C;simp [actualPalmTaggedDifferenceExact,actualCloudPermutation,actualPalmRealCoeffMap,Complex.sub_re]
    rw [he,actualPalmRealCoeffMapVacancy]
    simp [actualPalmRealCoeffMap,Complex.mul_re]

#print axioms actualPalmRealGraphPairLipschitz
#print axioms actualPalmRealGraphPairCylinder
#print axioms actualPalmRealGraphPairClosed
#print axioms actualPalmRealCoeffMapVacancy
#print axioms actualPalmRealCoeffMapOccupied
#print axioms actualPalmRealCoeffMapArrow
end
end ASEPTwoPin
