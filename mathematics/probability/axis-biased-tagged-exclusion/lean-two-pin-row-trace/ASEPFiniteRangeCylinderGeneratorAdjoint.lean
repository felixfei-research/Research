import ASEPFiniteRangeActualTagAdjoint
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000
def asepFiniteRangeDirectionForwardPair (ρ:ℝ) (z:Site) (u v:Finset Site→ℂ):ℂ:=
  (∑'x:Site,actualCylinderCoefficientInner u (actualPalmBulkSiteOperator ρ z x v))+
    actualCylinderCoefficientInner u (asepFiniteRangeTagMark ρ z v)

def asepFiniteRangeDirectionReversePair (ρ:ℝ) (z:Site) (u v:Finset Site→ℂ):ℂ:=
  (∑'x:Site,actualCylinderCoefficientInner (actualPalmBulkSiteOperator ρ (-z) x u) v)+
    actualCylinderCoefficientInner (asepFiniteRangeTagMark ρ (-z) u) v

theorem asepFiniteRangeDirectionAdjoint (ρ:ℝ) (z:Site) (hz:z≠0) (V W:Finset Site) (u v:Finset Site→ℂ)
    (hU:∀B,¬B⊆V→u B=0) (hV:∀B,¬B⊆W→v B=0):
    asepFiniteRangeDirectionForwardPair ρ z u v=asepFiniteRangeDirectionReversePair ρ z u v:=by
  unfold asepFiniteRangeDirectionForwardPair asepFiniteRangeDirectionReversePair
  rw [actualPalmBulkDirectionAdjoint ρ z hz V W u v hU hV,
    asepFiniteRangeTagAdjointDefect ρ z hz V W u v hU hV]
  have h:=actualPalmDirectionAdjointPairDefectCancel ρ z hz V W u v hU hV
  let X:=(∑'x:Site,actualCylinderCoefficientInner (actualPalmBulkSiteOperator ρ (-z) x u) v)
  let Y:=(∑'x:Site,actualCylinderCoefficientInner (actualPalmBulkSiteAdjointDefect ρ z x u) v)
  let Z:=actualCylinderCoefficientInner (asepFiniteRangeTagMark ρ (-z) u) v
  let T:=actualCylinderCoefficientInner (fun B=>actualVacancyBlock ρ (squeezeSite (-z)) u B-
    actualVacancyBlock ρ (squeezeSite z) u B) v
  change Y+T=0 at h
  change X+Y+(Z+T)=X+Z
  linear_combination h

def asepFiniteRangeDirectionGenerator (ρ:ℝ) (V:Finset Site) (z:Site) (g:Finset Site→ℂ):Finset Site→ℂ:=
  fun B=>(∑x∈actualPalmBulkAffectedSites V z,actualPalmBulkSiteOperator ρ z x g B)+
    asepFiniteRangeTagMark ρ z g B

theorem asepFiniteRangeDirectionGeneratorInnerRight (ρ:ℝ) (V W:Finset Site) (z:Site) (u v:Finset Site→ℂ)
    (hU:∀B,¬B⊆V→u B=0) (hV:∀B,¬B⊆W→v B=0):
    actualCylinderCoefficientInner u (asepFiniteRangeDirectionGenerator ρ W z v)=asepFiniteRangeDirectionForwardPair ρ z u v:=by
  unfold asepFiniteRangeDirectionGenerator asepFiniteRangeDirectionForwardPair
  rw [actualCylinderCoefficientInnerAddRight V u _ _ hU,actualCylinderCoefficientInnerSumRight _ V u hU]
  congr 1
  symm
  apply tsum_eq_sum
  intro x hx
  rw [actualPalmBulkSiteOperatorOutside ρ W _ x v hV hx]
  unfold actualCylinderCoefficientInner
  simp

theorem asepFiniteRangeDirectionGeneratorInnerLeft (ρ:ℝ) (V W:Finset Site) (z:Site) (u v:Finset Site→ℂ)
    (hU:∀B,¬B⊆V→u B=0) (hV:∀B,¬B⊆W→v B=0):
    actualCylinderCoefficientInner (asepFiniteRangeDirectionGenerator ρ V (-z) u) v=
      asepFiniteRangeDirectionReversePair ρ z u v:=by
  unfold asepFiniteRangeDirectionGenerator asepFiniteRangeDirectionReversePair
  rw [actualCylinderCoefficientInnerAddLeft W _ _ v hV,actualCylinderCoefficientInnerSumLeft _ W v hV]
  congr 1
  symm
  apply tsum_eq_sum
  intro x hx
  rw [actualPalmBulkSiteOperatorOutside ρ V _ x u hU hx]
  unfold actualCylinderCoefficientInner
  simp


def asepFiniteRangeCylinderGenerator (ρ:ℝ) (S:Finset Site) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ):Finset Site→ℂ:=
  fun B=>∑z∈S,(p z:ℂ)*asepFiniteRangeDirectionGenerator ρ V z g B

def asepFiniteRangeCylinderReflectedGenerator (ρ:ℝ) (S:Finset Site) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ):Finset Site→ℂ:=
  fun B=>∑z∈S,(p z:ℂ)*asepFiniteRangeDirectionGenerator ρ V (-z) g B

theorem asepFiniteRangeCylinderGeneratorAdjoint (ρ:ℝ) (S:Finset Site) (hS:∀z∈S,z≠0)
    (p:Site→ℝ) (V W:Finset Site) (u v:Finset Site→ℂ)
    (hU:∀B,¬B⊆V→u B=0) (hV:∀B,¬B⊆W→v B=0):
    actualCylinderCoefficientInner u (asepFiniteRangeCylinderGenerator ρ S p W v)=
      actualCylinderCoefficientInner (asepFiniteRangeCylinderReflectedGenerator ρ S p V u) v:=by
  unfold asepFiniteRangeCylinderGenerator asepFiniteRangeCylinderReflectedGenerator
  rw [actualCylinderCoefficientInnerSumRight _ V u hU,actualCylinderCoefficientInnerSumLeft _ W v hV]
  simp_rw [actualCylinderCoefficientInnerScaleRight V u _ hU,actualCylinderCoefficientInnerScaleLeft W _ v hV,
    asepFiniteRangeDirectionGeneratorInnerRight ρ V W _ u v hU hV,asepFiniteRangeDirectionGeneratorInnerLeft ρ V W _ u v hU hV]
  apply Finset.sum_congr rfl
  intro z hz
  rw [asepFiniteRangeDirectionAdjoint ρ z (hS z hz) V W u v hU hV]

theorem asepFiniteRangeCylinderRateAdd (ρ:ℝ) (S:Finset Site) (p q:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ):
    asepFiniteRangeCylinderGenerator ρ S (p+q) V g=
      fun B=>asepFiniteRangeCylinderGenerator ρ S p V g B+asepFiniteRangeCylinderGenerator ρ S q V g B:=by
  funext B
  unfold asepFiniteRangeCylinderGenerator
  simp [Pi.add_apply,Complex.ofReal_add,add_mul,Finset.sum_add_distrib]

#print axioms asepFiniteRangeDirectionForwardPair
#print axioms asepFiniteRangeDirectionReversePair
#print axioms asepFiniteRangeDirectionAdjoint
#print axioms asepFiniteRangeDirectionGenerator
#print axioms asepFiniteRangeDirectionGeneratorInnerRight
#print axioms asepFiniteRangeDirectionGeneratorInnerLeft
#print axioms asepFiniteRangeCylinderGenerator
#print axioms asepFiniteRangeCylinderReflectedGenerator
#print axioms asepFiniteRangeCylinderGeneratorAdjoint
#print axioms asepFiniteRangeCylinderRateAdd
end
end ASEPTwoPin
