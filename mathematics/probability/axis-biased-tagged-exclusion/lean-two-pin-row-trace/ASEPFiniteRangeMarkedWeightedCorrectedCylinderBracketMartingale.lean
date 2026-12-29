import ASEPFiniteRangeMarkedNaturalMartingaleLinear
import ASEPFiniteRangeMarkedWeightedMixedArrowEnergy
import ASEPFiniteRangeMarkedCorrectedCylinderBracketMartingale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  asepFiniteRangeMarkedWeightedRawMartingale D p k t a+asepFiniteRangeMarkedEnvMartingale D ρ p V g t a

def asepFiniteRangeMarkedWeightedJumpWeight (D:Finset Site) (k:{z:Site // z∈D}→ℝ) (i:{z:Site // z∈D}):ℝ:=k i

def asepFiniteRangeMarkedWeightedCorrectedCylinderBracket (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  (∑i:{z:Site // z∈D},∑j:{z:Site // z∈D},asepFiniteRangeMarkedWeightedJumpWeight D k i*asepFiniteRangeMarkedWeightedJumpWeight D k j*asepFiniteRangeMarkedRawCountBracket D p i j t a)+
  (∑i:{z:Site // z∈D},2*asepFiniteRangeMarkedWeightedJumpWeight D k i*asepFiniteRangeMarkedMixedBracket D ρ p i V g t a)+
  asepFiniteRangeMarkedCylinderBracket D ρ p V g t a

theorem asepFiniteRangeMarkedWeightedCorrectedCylinderSquareMinusBracket (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):
    (asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale D ρ p k V g t a)^2-asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g t a=
      (∑i:{z:Site // z∈D},∑j:{z:Site // z∈D},asepFiniteRangeMarkedWeightedJumpWeight D k i*asepFiniteRangeMarkedWeightedJumpWeight D k j*asepFiniteRangeMarkedRawProductMinusBracket D p i j t a)+
      (∑i:{z:Site // z∈D},2*asepFiniteRangeMarkedWeightedJumpWeight D k i*asepFiniteRangeMarkedMixedProductMinusBracket D ρ p i V g t a)+
      asepFiniteRangeMarkedCylinderSquareMinusBracket D ρ p V g t a:=by
  let w:=asepFiniteRangeMarkedWeightedJumpWeight D k
  let M:=fun i=>asepFiniteRangeMarkedCompensatedCount D p i t a
  let F:=asepFiniteRangeMarkedEnvMartingale D ρ p V g t a
  let A:=fun i j=>asepFiniteRangeMarkedRawCountBracket D p i j t a
  let B:=fun i=>asepFiniteRangeMarkedMixedBracket D ρ p i V g t a
  let C:=asepFiniteRangeMarkedCylinderBracket D ρ p V g t a
  change ((∑i:{z:Site // z∈D},w i*M i)+F)^2-((∑i:{z:Site // z∈D},∑j:{z:Site // z∈D},w i*w j*A i j)+(∑i:{z:Site // z∈D},2*w i*B i)+C)=
    (∑i:{z:Site // z∈D},∑j:{z:Site // z∈D},w i*w j*(M i*M j-A i j))+(∑i:{z:Site // z∈D},2*w i*(M i*F-B i))+(F^2-C)
  have H:(∑i:{z:Site // z∈D},∑j:{z:Site // z∈D},w i*w j*(M i*M j-A i j))=
    (∑i:{z:Site // z∈D},w i*M i)^2-(∑i:{z:Site // z∈D},∑j:{z:Site // z∈D},w i*w j*A i j):=by
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    congr 1
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have J:(∑i:{z:Site // z∈D},2*w i*(M i*F-B i))=2*(∑i:{z:Site // z∈D},w i*M i)*F-(∑i:{z:Site // z∈D},2*w i*B i):=by
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [H,J]
  ring

theorem asepFiniteRangeMarkedWeightedCorrectedCylinderBracketMartingale (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    asepFiniteRangeMarkedNaturalMartingaleProperty D (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)
      (fun t a=>(asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale D ρ p k V g t a)^2-asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g t a):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let w:=asepFiniteRangeMarkedWeightedJumpWeight D k
  have H1:asepFiniteRangeMarkedNaturalMartingaleProperty D μ (fun t a=>∑i:{z:Site // z∈D},∑j:{z:Site // z∈D},w i*w j*asepFiniteRangeMarkedRawProductMinusBracket D p i j t a):=by
    apply asepFiniteRangeMarkedNaturalMartingaleFiniteSum D μ univ
    intro i _
    apply asepFiniteRangeMarkedNaturalMartingaleFiniteSum D μ univ
    intro j _
    exact asepFiniteRangeMarkedNaturalMartingaleScale D μ _ (asepFiniteRangeMarkedRawBracketProductMartingale D ρ hρ hρ1 p hp i j) _
  have H2:asepFiniteRangeMarkedNaturalMartingaleProperty D μ (fun t a=>∑i:{z:Site // z∈D},2*w i*asepFiniteRangeMarkedMixedProductMinusBracket D ρ p i V g t a):=by
    apply asepFiniteRangeMarkedNaturalMartingaleFiniteSum D μ univ
    intro i _
    exact asepFiniteRangeMarkedNaturalMartingaleScale D μ _ (asepFiniteRangeMarkedMixedBracketProductMartingale D hD ρ hρ hρ1 p hp hpos i V g hg hR) _
  have H3:asepFiniteRangeMarkedNaturalMartingaleProperty D μ (asepFiniteRangeMarkedCylinderSquareMinusBracket D ρ p V g):=
    asepFiniteRangeMarkedCylinderBracketSquareMartingale D hD ρ hρ hρ1 p hp hpos V g hg hR
  have H:=asepFiniteRangeMarkedNaturalMartingaleAdd D μ _ _ (asepFiniteRangeMarkedNaturalMartingaleAdd D μ _ _ H1 H2) H3
  convert H using 1
  funext t a
  exact asepFiniteRangeMarkedWeightedCorrectedCylinderSquareMinusBracket D ρ p k V g t a

#print axioms asepFiniteRangeMarkedWeightedCorrectedCylinderSquareMinusBracket
#print axioms asepFiniteRangeMarkedWeightedCorrectedCylinderBracketMartingale
end
end ASEPTwoPin
