import ASEPActualPalmMarkedNaturalMartingaleLinear
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def actualPalmMarkedWeightedRawMartingale (p:Fin 4→ℝ) (k:Fin 4→ℝ) (T:NNReal) (a:ActualPalmMarkedRealTimePath):ℝ:=
  ∑i:Fin 4,k i*actualPalmMarkedCompensatedCount p i T a

def actualPalmMarkedWeightedCorrectedCylinderMartingale (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal) (a:ActualPalmMarkedRealTimePath):ℝ:=
  actualPalmMarkedWeightedRawMartingale p k t a+actualPalmMarkedEnvMartingale ρ p V g t a


def actualPalmMarkedWeightedCorrectedCylinderBracket (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal) (a:ActualPalmMarkedRealTimePath):ℝ:=
  (∑i:Fin 4,∑j:Fin 4,k i*k j*actualPalmMarkedRawCountBracket p i j t a)+
  (∑i:Fin 4,2*k i*actualPalmMarkedMixedBracket ρ p i V g t a)+
  actualPalmMarkedCylinderBracket ρ p V g t a

theorem actualPalmMarkedWeightedCorrectedCylinderSquareMinusBracket (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal) (a:ActualPalmMarkedRealTimePath):
    (actualPalmMarkedWeightedCorrectedCylinderMartingale ρ p k V g t a)^2-actualPalmMarkedWeightedCorrectedCylinderBracket ρ p k V g t a=
      (∑i:Fin 4,∑j:Fin 4,k i*k j*actualPalmMarkedRawProductMinusBracket p i j t a)+
      (∑i:Fin 4,2*k i*actualPalmMarkedMixedProductMinusBracket ρ p i V g t a)+
      actualPalmMarkedCylinderSquareMinusBracket ρ p V g t a:=by
  let w:=k
  let M:=fun i=>actualPalmMarkedCompensatedCount p i t a
  let F:=actualPalmMarkedEnvMartingale ρ p V g t a
  let A:=fun i j=>actualPalmMarkedRawCountBracket p i j t a
  let B:=fun i=>actualPalmMarkedMixedBracket ρ p i V g t a
  let C:=actualPalmMarkedCylinderBracket ρ p V g t a
  change ((∑i:Fin 4,w i*M i)+F)^2-((∑i:Fin 4,∑j:Fin 4,w i*w j*A i j)+(∑i:Fin 4,2*w i*B i)+C)=
    (∑i:Fin 4,∑j:Fin 4,w i*w j*(M i*M j-A i j))+(∑i:Fin 4,2*w i*(M i*F-B i))+(F^2-C)
  have H:(∑i:Fin 4,∑j:Fin 4,w i*w j*(M i*M j-A i j))=
    (∑i:Fin 4,w i*M i)^2-(∑i:Fin 4,∑j:Fin 4,w i*w j*A i j):=by
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    congr 1
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have J:(∑i:Fin 4,2*w i*(M i*F-B i))=2*(∑i:Fin 4,w i*M i)*F-(∑i:Fin 4,2*w i*B i):=by
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [H,J]
  ring

theorem actualPalmMarkedWeightedCorrectedCylinderBracketMartingale (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    actualPalmMarkedNaturalMartingaleProperty (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)
      (fun t a=>(actualPalmMarkedWeightedCorrectedCylinderMartingale ρ p k V g t a)^2-actualPalmMarkedWeightedCorrectedCylinderBracket ρ p k V g t a):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let w:=k
  have H1:actualPalmMarkedNaturalMartingaleProperty μ (fun t a=>∑i:Fin 4,∑j:Fin 4,w i*w j*actualPalmMarkedRawProductMinusBracket p i j t a):=by
    apply actualPalmMarkedNaturalMartingaleFiniteSum μ univ
    intro i _
    apply actualPalmMarkedNaturalMartingaleFiniteSum μ univ
    intro j _
    exact actualPalmMarkedNaturalMartingaleScale μ _ (actualPalmMarkedRawBracketProductMartingale ρ hρ hρ1 p hp hpos i j) _
  have H2:actualPalmMarkedNaturalMartingaleProperty μ (fun t a=>∑i:Fin 4,2*w i*actualPalmMarkedMixedProductMinusBracket ρ p i V g t a):=by
    apply actualPalmMarkedNaturalMartingaleFiniteSum μ univ
    intro i _
    exact actualPalmMarkedNaturalMartingaleScale μ _ (actualPalmMarkedMixedBracketProductMartingale ρ hρ hρ1 p hp hpos i V g hg hR) _
  have H3:actualPalmMarkedNaturalMartingaleProperty μ (actualPalmMarkedCylinderSquareMinusBracket ρ p V g):=
    actualPalmMarkedCylinderBracketSquareMartingale ρ hρ hρ1 p hp hpos V g hg hR
  have H:=actualPalmMarkedNaturalMartingaleAdd μ _ _ (actualPalmMarkedNaturalMartingaleAdd μ _ _ H1 H2) H3
  convert H using 1
  funext t a
  exact actualPalmMarkedWeightedCorrectedCylinderSquareMinusBracket ρ p k V g t a

#print axioms actualPalmMarkedWeightedCorrectedCylinderSquareMinusBracket
#print axioms actualPalmMarkedWeightedCorrectedCylinderBracketMartingale
end
end ASEPTwoPin
