import ASEPActualPalmAdjointPuncturedDefect
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualCylinderCoefficientInnerFiniteRight (W:Finset Site) (u v:Finset Site→ℂ) (hV:∀B,¬B⊆W→v B=0):
    actualCylinderCoefficientInner u v=∑B∈W.powerset,star (u B)*v B:=by
  unfold actualCylinderCoefficientInner
  exact tsum_eq_sum (fun B hB=>by rw [hV B (fun h=>hB (Finset.mem_powerset.mpr h)),mul_zero])

theorem actualPalmBulkAdjointDefectPairSupport (ρ:ℝ) (z x:Site) (V W:Finset Site) (u v:Finset Site→ℂ)
    (hU:∀B,¬B⊆V→u B=0) (hV:∀B,¬B⊆W→v B=0) (hX:x∉actualPalmBulkAffectedSites (V∪W) z):
    actualCylinderCoefficientInner (actualPalmBulkSiteAdjointDefect ρ z x u) v=0:=by
  rw [actualCylinderCoefficientInnerFiniteRight W _ _ hV]
  apply Finset.sum_eq_zero
  intro B hB
  rw [actualPalmBulkAdjointDefectSupport ρ z x V W u hU hX B (Finset.mem_powerset.mp hB),star_zero,zero_mul]

theorem actualPalmDirectionAdjointPairDefectCancel (ρ:ℝ) (z:Site) (hz:z≠0) (V W:Finset Site) (u v:Finset Site→ℂ)
    (hU:∀B,¬B⊆V→u B=0) (hV:∀B,¬B⊆W→v B=0):
    (∑'x:Site,actualCylinderCoefficientInner (actualPalmBulkSiteAdjointDefect ρ z x u) v)+
      actualCylinderCoefficientInner (fun B=>actualVacancyBlock ρ (squeezeSite (-z)) u B-actualVacancyBlock ρ (squeezeSite z) u B) v=0:=by
  let X:=actualPalmBulkAffectedSites (V∪W) z
  rw [tsum_eq_sum (s:=X) (actualPalmBulkAdjointDefectPairSupport ρ z · V W u v hU hV)]
  simp_rw [actualCylinderCoefficientInnerFiniteRight W _ v hV]
  rw [Finset.sum_comm,←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro B hB
  rw [←Finset.sum_mul,←add_mul]; simp only [Complex.star_def]; rw [←map_sum,←map_add]
  have hsum:(∑x∈X,actualPalmBulkSiteAdjointDefect ρ z x u B)+
      (actualVacancyBlock ρ (squeezeSite (-z)) u B-actualVacancyBlock ρ (squeezeSite z) u B)=0:=by
    rw [←tsum_eq_sum (L:=SummationFilter.unconditional Site) (f:=fun x:Site=>actualPalmBulkSiteAdjointDefect ρ z x u B) (s:=X) (fun x hx=>actualPalmBulkAdjointDefectSupport ρ z x V W u hU hx B (Finset.mem_powerset.mp hB))]
    exact actualPalmDirectionAdjointDefectCancel ρ z hz V u hU B
  rw [hsum,map_zero,zero_mul]

#print axioms actualPalmBulkAdjointDefectPairSupport
#print axioms actualPalmDirectionAdjointPairDefectCancel
end
end ASEPTwoPin
