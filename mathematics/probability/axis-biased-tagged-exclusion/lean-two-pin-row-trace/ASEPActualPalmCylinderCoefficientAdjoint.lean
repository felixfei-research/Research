import ASEPActualPalmBulkMarkSupport
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmBulkSitePairSummableRight (ρ:ℝ) (z:Site) (W:Finset Site) (u v:Finset Site→ℂ)
    (hV:∀B,¬B⊆W→v B=0):
    Summable (fun x:Site=>actualCylinderCoefficientInner u (actualPalmBulkSiteOperator ρ z x v)):=by
  apply summable_of_ne_finset_zero (s:=actualPalmBulkAffectedSites W z)
  intro x hx
  rw [actualPalmBulkSiteOperatorOutside ρ W z x v hV hx]
  unfold actualCylinderCoefficientInner
  simp

theorem actualPalmBulkSitePairSummableLeft (ρ:ℝ) (z:Site) (V:Finset Site) (u v:Finset Site→ℂ)
    (hU:∀B,¬B⊆V→u B=0):
    Summable (fun x:Site=>actualCylinderCoefficientInner (actualPalmBulkSiteOperator ρ z x u) v):=by
  apply summable_of_ne_finset_zero (s:=actualPalmBulkAffectedSites V z)
  intro x hx
  rw [actualPalmBulkSiteOperatorOutside ρ V z x u hU hx]
  unfold actualCylinderCoefficientInner
  simp

theorem actualPalmBulkDirectionAdjoint (ρ:ℝ) (z:Site) (hz:z≠0) (V W:Finset Site) (u v:Finset Site→ℂ)
    (hU:∀B,¬B⊆V→u B=0) (hV:∀B,¬B⊆W→v B=0):
    (∑'x:Site,actualCylinderCoefficientInner u (actualPalmBulkSiteOperator ρ z x v))=
      (∑'x:Site,actualCylinderCoefficientInner (actualPalmBulkSiteOperator ρ (-z) x u) v)+
      (∑'x:Site,actualCylinderCoefficientInner (actualPalmBulkSiteAdjointDefect ρ z x u) v):=by
  simp_rw [actualPalmBulkSiteOperatorAdjointExact ρ z hz _ V W u v hU hV]
  have hs1:Summable (fun x:Site=>actualCylinderCoefficientInner (actualPalmBulkSiteOperator ρ (-z) (x+z) u) v):=
    (Equiv.addRight z).summable_iff.mpr (actualPalmBulkSitePairSummableLeft ρ (-z) V u v hU)
  have hs2:Summable (fun x:Site=>actualCylinderCoefficientInner (actualPalmBulkSiteAdjointDefect ρ z x u) v):=
    summable_of_ne_finset_zero (s:=actualPalmBulkAffectedSites (V∪W) z) (actualPalmBulkAdjointDefectPairSupport ρ z · V W u v hU hV)
  rw [hs1.tsum_add hs2]
  have he:(∑'x:Site,actualCylinderCoefficientInner (actualPalmBulkSiteOperator ρ (-z) (x+z) u) v)=
      ∑'x:Site,actualCylinderCoefficientInner (actualPalmBulkSiteOperator ρ (-z) x u) v:=
    (Equiv.addRight z).tsum_eq (fun x:Site=>actualCylinderCoefficientInner (actualPalmBulkSiteOperator ρ (-z) x u) v)
  rw [he]

def actualPalmCylinderDirectionForwardPair (ρ:ℝ) (j:TaggedShiftKind) (u v:Finset Site→ℂ):ℂ:=
  (∑'x:Site,actualCylinderCoefficientInner u (actualPalmBulkSiteOperator ρ (actualPalmDirection j) x v))+
    actualCylinderCoefficientInner u (actualPalmTaggedMarkOperator ρ j v)

def actualPalmCylinderDirectionReversePair (ρ:ℝ) (j:TaggedShiftKind) (u v:Finset Site→ℂ):ℂ:=
  (∑'x:Site,actualCylinderCoefficientInner (actualPalmBulkSiteOperator ρ (actualPalmDirection (actualPalmReverseTagKind j)) x u) v)+
    actualCylinderCoefficientInner (actualPalmTaggedMarkOperator ρ (actualPalmReverseTagKind j) u) v

theorem actualPalmCylinderDirectionAdjoint (ρ:ℝ) (j:TaggedShiftKind) (V W:Finset Site) (u v:Finset Site→ℂ)
    (hU:∀B,¬B⊆V→u B=0) (hV:∀B,¬B⊆W→v B=0):
    actualPalmCylinderDirectionForwardPair ρ j u v=actualPalmCylinderDirectionReversePair ρ j u v:=by
  unfold actualPalmCylinderDirectionForwardPair actualPalmCylinderDirectionReversePair
  rw [actualPalmBulkDirectionAdjoint ρ (actualPalmDirection j) (actualPalmDirection_nonzero j) V W u v hU hV,
    actualPalmTaggedMarkAdjointDefect ρ j V W u v hU hV,actualPalmReverseTagDirection]
  have h:=actualPalmDirectionAdjointPairDefectCancel ρ (actualPalmDirection j) (actualPalmDirection_nonzero j) V W u v hU hV
  let X:=(∑'x:Site,actualCylinderCoefficientInner (actualPalmBulkSiteOperator ρ (-actualPalmDirection j) x u) v)
  let Y:=(∑'x:Site,actualCylinderCoefficientInner (actualPalmBulkSiteAdjointDefect ρ (actualPalmDirection j) x u) v)
  let Z:=actualCylinderCoefficientInner (actualPalmTaggedMarkOperator ρ (actualPalmReverseTagKind j) u) v
  let T:=actualCylinderCoefficientInner (fun B=>actualVacancyBlock ρ (squeezeSite (-actualPalmDirection j)) u B-
    actualVacancyBlock ρ (squeezeSite (actualPalmDirection j)) u B) v
  change Y+T=0 at h
  change X+Y+(Z+T)=X+Z
  linear_combination h

def actualPalmCylinderForwardPair (ρ:ℝ) (p:Fin 4→ℝ) (u v:Finset Site→ℂ):ℂ:=
  ∑i:Fin 4,(p i:ℂ)*actualPalmCylinderDirectionForwardPair ρ (actualNearestTagKind i) u v

def actualPalmCylinderReversePair (ρ:ℝ) (p:Fin 4→ℝ) (u v:Finset Site→ℂ):ℂ:=
  ∑i:Fin 4,(p i:ℂ)*actualPalmCylinderDirectionReversePair ρ (actualNearestTagKind i) u v

theorem actualPalmCylinderForwardReverseAdjoint (ρ:ℝ) (p:Fin 4→ℝ) (V W:Finset Site) (u v:Finset Site→ℂ)
    (hU:∀B,¬B⊆V→u B=0) (hV:∀B,¬B⊆W→v B=0):
    actualPalmCylinderForwardPair ρ p u v=actualPalmCylinderReversePair ρ p u v:=by
  unfold actualPalmCylinderForwardPair actualPalmCylinderReversePair
  simp_rw [actualPalmCylinderDirectionAdjoint ρ _ V W u v hU hV]

#print axioms actualPalmBulkDirectionAdjoint
#print axioms actualPalmCylinderDirectionAdjoint
#print axioms actualPalmCylinderForwardReverseAdjoint
end
end ASEPTwoPin
