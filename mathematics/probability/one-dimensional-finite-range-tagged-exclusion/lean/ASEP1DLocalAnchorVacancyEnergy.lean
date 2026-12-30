import ASEP1DLocalVacancyGeometry
import ASEP1DOrderArrowBranchLaw
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def anchorVacancySet (L:ℤ):Set (ℤ→Bool):=
  {η|labTwoSided η∧orderPosition η 1≤L∧∃v:ℤ,|v|≤L∧palmOccupation η v=false}
theorem anchorVacancySet_measurable (L:ℤ):MeasurableSet (anchorVacancySet L):=by
  have H:{η:ℤ→Bool|∃v:ℤ,|v|≤L∧palmOccupation η v=false}=
      ⋃v:ℤ,{η:ℤ→Bool| |v|≤L∧palmOccupation η v=false}:=by ext η;simp
  unfold anchorVacancySet
  change MeasurableSet ({η:ℤ→Bool|labTwoSided η}∩({η:ℤ→Bool| orderPosition η 1≤L}∩{η:ℤ→Bool|∃v:ℤ,|v|≤L∧palmOccupation η v=false}))
  apply labTwoSided_measurable.inter
  apply MeasurableSet.inter
  · exact (orderPosition_measurable 1) measurableSet_Iic
  · rw [H]
    apply MeasurableSet.iUnion
    intro v
    by_cases hv:|v|≤L
    · have he:{η:ℤ→Bool| |v|≤L∧palmOccupation η v=false}=(fun η=>palmOccupation η v) ⁻¹' {false}:=by ext η;simp [hv]
      rw [he]
      exact (palmOccupation_eval_measurable v) (measurableSet_singleton false)
    · simp [hv]
theorem localAnchorVacancy_energy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hS:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (L:ℤ) (hL:0≤L) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    δ*(∫η in anchorVacancySet L,adjacentAnchorCost F η ∂palmMeasure ρ hρ hρ1)≤
      localAnchorRateConstant L (2*L.natAbs+1)*markedFiniteEnergy ρ hρ hρ1 S p (L+4*((2*L.natAbs+1:ℕ):ℤ)+2) F:=by
  apply localAnchorRateEnergy_open ρ hρ hρ1 S p hp δ hδ hS hP L hL (2*L.natAbs+1) _ (anchorVacancySet_measurable L) F hF C hC
  intro η hη
  obtain ⟨hI,h1,v,hV,hv⟩:=hη
  exact ⟨hI,localVacancy_geometry η hI L v hL hv hV h1⟩
#print axioms anchorVacancySet_measurable
#print axioms localAnchorVacancy_energy
end
end ASEP1D
