import ASEP1DLocalAnchorPullbackEnergy
import ASEP1DOrderArrowBranchIntegral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem reroot_crossedAnchor_mem (η:ℤ→Bool) (hη:labTwoSided η) (a b v j L:ℤ)
    (hL:b-a≤L) (hV:a≤v∧v≤b) (hv:palmOccupation η v=false)
    (hj:a≤orderPosition η j) (hj':orderPosition η (j+1)≤b):
    orderReroot η j∈anchorVacancySet L:=by
  have H:=orderPosition_strictMono η (show j<j+1 by omega)
  refine ⟨⟨orderReroot_unboundedRight η j hη.1 hη.2,orderReroot_unboundedLeft η j hη.1 hη.2⟩,?_,v-orderPosition η j,?_,?_⟩
  · rw [orderPosition_reroot η j 1 hη.1 hη.2];omega
  · rw [abs_le];omega
  · rw [orderReroot_palm η j hη.1 hη.2,show orderPosition η j+(v-orderPosition η j)=v by ring]
    exact hv
theorem reroot_restrict_map_le (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (j:ℤ) (E:Set (ℤ→Bool)):
    Measure.map (fun η=>orderReroot η j) ((palmMeasure ρ hρ hρ1).restrict E)≤palmMeasure ρ hρ hρ1:=by
  let μ:=palmMeasure ρ hρ hρ1
  have hR:Measurable (fun η:ℤ→Bool=>orderReroot η j):=orderReroot_variable_measurable id (fun _=>j) measurable_id measurable_const
  calc
    _≤Measure.map (fun η=>orderReroot η j) μ:=Measure.map_mono Measure.restrict_le_self hR
    _=μ:=orderReroot_preservesPalm ρ hρ hρ1 j
theorem orderArrowReroot_branch_map_le (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (u z d j:ℤ)
    (E:Set (ℤ→Bool)) (hE:E⊆orderArrowBranch u z d):
    Measure.map (fun η=>orderReroot (orderArrowUpdate η u z) j) ((palmMeasure ρ hρ hρ1).restrict E)≤palmMeasure ρ hρ hρ1:=by
  let μ:=palmMeasure ρ hρ hρ1
  have hR:Measurable (fun η:ℤ→Bool=>orderReroot η j):=orderReroot_variable_measurable id (fun _=>j) measurable_id measurable_const
  have hU:=orderArrowUpdate_measurable u z
  have H:μ.restrict E≤μ.restrict (orderArrowBranch u z d):=Measure.restrict_mono hE le_rfl
  change Measure.map ((fun η=>orderReroot η j)∘(orderArrowUpdate · u z)) (μ.restrict E)≤μ
  rw [←Measure.map_map hR hU]
  have H1:Measure.map (orderArrowUpdate · u z) (μ.restrict E)≤Measure.map (orderArrowUpdate · u z) (μ.restrict (orderArrowBranch u z d)):=Measure.map_mono H hU
  calc
    _≤Measure.map (fun η=>orderReroot η j) (Measure.map (orderArrowUpdate · u z) (μ.restrict (orderArrowBranch u z d))):=Measure.map_mono H1 hR
    _=Measure.map (fun η=>orderReroot η j) (μ.restrict (orderArrowBranch (u+z-d) (-z) (-d))):=by unfold μ;rw [orderArrowBranch_law]
    _≤μ:=reroot_restrict_map_le ρ hρ hρ1 j _
#print axioms reroot_crossedAnchor_mem
#print axioms reroot_restrict_map_le
#print axioms orderArrowReroot_branch_map_le
end
end ASEP1D
