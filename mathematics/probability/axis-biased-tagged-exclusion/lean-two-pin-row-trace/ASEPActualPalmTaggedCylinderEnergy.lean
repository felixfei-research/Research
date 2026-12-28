import ASEPActualPalmBulkCylinderEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1800000

def actualPalmTagSupport (V:Finset Site) (j:TaggedShiftKind):Finset Site:=
  V∪V.map (actualPalmSiteEquiv j).toEmbedding

theorem actualPalmTagSupportExact (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0) (j:TaggedShiftKind):
    ∀B,¬B⊆actualPalmTagSupport V j→actualPalmTaggedDifference j g B=0:=by
  intro B hB
  let e:=actualPalmSiteEquiv j
  have h1:¬B⊆V:=fun h=>hB (h.trans (Finset.subset_union_left))
  have h2:¬B.map e.symm.toEmbedding⊆V:=by
    intro h
    apply hB
    intro z hz
    apply Finset.mem_union_right
    exact Finset.mem_map.mpr ⟨e.symm z,h (Finset.mem_map.mpr ⟨z,hz,rfl⟩),e.apply_symm_apply z⟩
  rw [actualPalmTaggedDifferenceExact]
  change g (B.map e.symm.toEmbedding)-g B=0
  rw [hG _ h2,hG _ h1,sub_self]

theorem actualPalmFullTagDegreeRestriction (j:TaggedShiftKind) (g:Finset Site→ℂ):
    actualPalmFullTaggedCoefficients j (actualCloudDegreeRestriction g)=actualPalmTaggedDifference j g:=by
  funext B
  unfold actualPalmFullTaggedCoefficients
  rw [actualPalmTaggedDifferenceExact,actualPalmTaggedDifferenceExact]
  unfold actualCloudPermutation actualCloudDegreeRestriction
  simp

def actualPalmTagCylinderEnergy (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ):ℝ≥0∞:=
  ∑ i:Fin 4,ENNReal.ofReal ((p i/2)*actualVacancySpectatorForm ρ (Real.sqrt (ρ*(1-ρ)))
    (actualVacancySiteCoefficients ((actualPalmTagSupport V (actualNearestTagKind i)).erase (actualNearestLanding i))
      (actualNearestLanding i) (actualPalmTaggedDifference (actualNearestTagKind i) g)))

theorem actualPalmTagCylinderEnergyExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    actualPalmTagCylinderEnergy ρ p V g=
      ∑i:Fin 4,ENNReal.ofReal (p i/2)*actualPalmTaggedVacancyEnergy ρ (actualNearestLanding i)
        (actualNearestTagKind i) (actualCloudDegreeRestriction g):=by
  unfold actualPalmTagCylinderEnergy
  apply Finset.sum_congr rfl
  intro i _
  let j:=actualNearestTagKind i
  let a:=actualNearestLanding i
  let U:=actualPalmTagSupport V j
  let S:=U.erase a
  let d:=actualPalmTaggedDifference j g
  have hS:U⊆insert a S:=by
    intro z hz
    by_cases h:z=a
    · simp [h]
    · simp [S,h,hz]
  have hd:∀B,¬B⊆insert a S→d B=0:=fun B h=>actualPalmTagSupportExact V g hG j B (fun h'=>h (h'.trans hS))
  change ENNReal.ofReal ((p i/2)*actualVacancySpectatorForm ρ (Real.sqrt (ρ*(1-ρ))) (actualVacancySiteCoefficients S a d))=
    ENNReal.ofReal (p i/2)*actualPalmTaggedVacancyEnergy ρ a j (actualCloudDegreeRestriction g)
  rw [ENNReal.ofReal_mul (div_nonneg (hp i) (by norm_num)),actualVacancyFiniteSupportLift S a (Finset.notMem_erase _ _) d hd ρ hρ hρ1]
  unfold actualPalmTaggedVacancyEnergy
  rw [actualPalmFullTagDegreeRestriction]

def actualPalmCylinderCarreDuChamp (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ):ℝ≥0∞:=
  actualPalmBulkCylinderEnergy ρ p V g+actualPalmTagCylinderEnergy ρ p V g

theorem actualPalmCylinderCarreDuChampExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    actualPalmCylinderCarreDuChamp ρ p V g=
      actualPalmSymmetricCoefficientEnergy ρ (ENNReal.ofReal ((p 0+p 1)/8)) (ENNReal.ofReal ((p 2+p 3)/8))
        (fun i=>ENNReal.ofReal (p i/2)) (actualCloudDegreeRestriction g):=by
  unfold actualPalmCylinderCarreDuChamp actualPalmSymmetricCoefficientEnergy
  rw [actualPalmBulkCylinderEnergyExact ρ hρ hρ1 p hp V g hG,actualPalmTagCylinderEnergyExact ρ hρ hρ1 p hp V g hG]

#print axioms actualPalmTagCylinderEnergyExact
#print axioms actualPalmCylinderCarreDuChampExact
end
end ASEPTwoPin
