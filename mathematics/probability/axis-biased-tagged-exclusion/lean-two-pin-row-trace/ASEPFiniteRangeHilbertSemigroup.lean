import ASEPFiniteRangeHilbertRangeSemigroup
import ASEPActualPalmHilbertSemigroup
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def asepFiniteRangeHilbertRangeContinuous (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t):actualPalmSupL2Range ρ hρ hρ1→L[ℂ]GlobalCloudL2:=
  (actualPalmSupL2Range ρ hρ hρ1).subtypeL.comp
    ((asepFiniteRangeHilbertRangeLinear ρ hρ hρ1 D hD p hp t ht).mkContinuous 1
      (fun f=>by simpa only [one_mul] using asepFiniteRangeHilbertRangeStepContract ρ hρ hρ1 D hD p hp t ht f))

def asepFiniteRangeHilbertSemigroup (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t):GlobalCloudL2→L[ℂ]GlobalCloudL2:=
  (asepFiniteRangeHilbertRangeContinuous ρ hρ hρ1 D hD p hp t ht).extend (actualPalmSupL2Range ρ hρ hρ1).subtypeL
    (actualPalmSupL2RangeInclusionDense ρ hρ hρ1) isometry_subtype_coe.isUniformInducing

theorem asepFiniteRangeHilbertSemigroupIntertwine (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F:actualPalmCylinderSupClosure):
    asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp t ht (actualPalmSupClosureL2Map ρ hρ hρ1 F)=
      actualPalmSupClosureL2Map ρ hρ hρ1 (asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp t ht F):=by
  unfold asepFiniteRangeHilbertSemigroup
  change (asepFiniteRangeHilbertRangeContinuous ρ hρ hρ1 D hD p hp t ht).extend _ _ _
    ((actualPalmSupL2Range ρ hρ hρ1).subtypeL (actualPalmSupL2RangeOf ρ hρ hρ1 F))=_
  rw [ContinuousLinearMap.extend_eq]
  exact congrArg Subtype.val (asepFiniteRangeHilbertRangeStepExact ρ hρ hρ1 D hD p hp t ht F)

theorem asepFiniteRangeHilbertSemigroupContract (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (f:GlobalCloudL2):
    ‖asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp t ht f‖≤‖f‖:=by
  refine (actualPalmSupL2RangeInclusionDense ρ hρ hρ1).induction_on (p:=fun f=>‖asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp t ht f‖≤‖f‖) f ?_ ?_
  · exact isClosed_le (asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp t ht).continuous.norm continuous_norm
  · intro g
    obtain ⟨F,hF⟩:=g.property
    change ‖asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp t ht (g:GlobalCloudL2)‖≤‖(g:GlobalCloudL2)‖
    change actualPalmSupClosureL2Map ρ hρ hρ1 F=(g:GlobalCloudL2) at hF
    rw [←hF,asepFiniteRangeHilbertSemigroupIntertwine]
    exact asepFiniteRangeSupL2Contraction ρ hρ hρ1 D hD p hp t ht F

#print axioms asepFiniteRangeHilbertSemigroupIntertwine
#print axioms asepFiniteRangeHilbertSemigroupContract
end
end ASEPTwoPin
