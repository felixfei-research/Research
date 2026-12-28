import ASEPActualDegreeOneUniformResidualDual
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualDegreeOneShiftSingletonZero (q:Fin 2→ℤ):
    jointShiftCloud q ({(0,0)}:Finset Site)={(q 0,q 1)}:=by
  unfold jointShiftCloud horizontalShiftCloud verticalShiftCloud
  simp only [Finset.map_singleton,Equiv.toEmbedding_apply]
  simp [verticalShiftEquiv,horizontalShiftEquiv,verticalShiftSite,horizontalShiftSite]

theorem actualDegreeOneLineZero (u:JointOrbitSeq):
    jointLineSeq 1 (by omega) {(0,0)} (by simp) (actualDegreeOneCloudCoeff u) (actualDegreeOneCloudCoeff_summable u)=u:=by
  apply Subtype.ext
  funext q
  change jointLineSeq 1 (by omega) {(0,0)} (by simp) (actualDegreeOneCloudCoeff u) (actualDegreeOneCloudCoeff_summable u) q=u q
  rw [jointLineSeq_val,actualDegreeOneShiftSingletonZero,actualDegreeOneCloudCoeff_singleton]
  have h:actualPalmSiteIndex (q 0,q 1)=q:=by funext i;fin_cases i <;> rfl
  rw [h]

theorem actualDegreeOneFiberLine (u:JointOrbitSeq) (x:Site):
    ∀ᵐ z:UnitTorus2 ∂volume,
      actualReferenceFiberOfSpectrum 1 (by omega) (actualDegreeOneCloudCoeff u) (actualDegreeOneCloudCoeff_summable u) z {x}=
      mFourier (-(actualPalmSiteIndex x)) z*jointMomentumSpectrum u z:=by
  have h:=actualReferenceSpectrum_line 1 (by omega) (actualDegreeOneCloudCoeff u) (actualDegreeOneCloudCoeff_summable u) {(0,0)} (by simp)
  rw [actualDegreeOneLineZero] at h
  filter_upwards [h] with z hz
  have hc:=actualReferenceSpectrum_covariant 1 (by omega) (actualDegreeOneCloudCoeff u) (actualDegreeOneCloudCoeff_summable u) z (actualPalmSiteIndex x) {(0,0)}
  rw [actualDegreeOneShiftSingletonZero] at hc
  have hh:((actualPalmSiteIndex x) 0,(actualPalmSiteIndex x) 1)=x:=rfl
  rw [hh,←hz] at hc
  exact hc

theorem actualDegreeOneBulkPairUnique (v:Site) (hv:v≠(0,0)) (B:ActualBulkChildPair 1 v):
    B.val={(0,0),v}:=by
  have hsub:({(0,0),v}:Finset Site)⊆B.val:=by
    intro x hx
    simp at hx
    rcases hx with rfl|rfl
    · exact B.property.2.1
    · exact B.property.2.2
  symm
  apply Finset.eq_of_subset_of_card_le hsub
  rw [B.property.1,Finset.card_insert_of_notMem (by simpa using Ne.symm hv)]
  simp

theorem actualDegreeOneBulkFiberPairExact (v:Site) (hv:v≠(0,0)) (f g:Finset Site→ℂ):
    actualBulkFiberPair 1 v f g=star (g {(0,0),v})*(f {(0,0)}-f {v}):=by
  let B:ActualBulkChildPair 1 v:=⟨{(0,0),v},by
    constructor
    · rw [Finset.card_insert_of_notMem (by simpa using Ne.symm hv)];simp
    · simp⟩
  unfold actualBulkFiberPair
  rw [tsum_eq_single B]
  · change star (g {(0,0),v})*(f (({(0,0),v}:Finset Site).erase v)-f (({(0,0),v}:Finset Site).erase (0,0)))=_
    have h1:({(0,0),v}:Finset Site).erase v={(0,0)}:=by
      ext x;simp
      constructor
      · tauto
      · intro h;subst x;exact ⟨Ne.symm hv,Or.inl rfl⟩
    have h2:({(0,0),v}:Finset Site).erase (0,0)={v}:=by simp [Ne.symm hv]
    rw [h1,h2]
  · intro C h
    exact False.elim (h (Subtype.ext (actualDegreeOneBulkPairUnique v hv C)))

#print axioms actualDegreeOneFiberLine
#print axioms actualDegreeOneBulkFiberPairExact
end
end ASEPTwoPin
