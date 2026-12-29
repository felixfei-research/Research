import ASEPFiniteRangeTagHopCylinderPrefix
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

def asepFiniteRangeCylinderTagNorm (ρ:ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0) (z:Site):ℝ:=
  ‖actualPalmCylinderLp _ _ (asepFiniteRangeTagMarkSupport ρ V z g hG)‖

theorem asepFiniteRangeTagTwoHopEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (z w:Site) (hz:z≠0) (hw:w≠0) (hy:z+w≠0):
    let f:=actualPalmCylinderLp V g hG
    asepFiniteRangeCylinderTagNorm ρ V g hG (z+w)≤
      asepFiniteRangePhysicalSwapNorm f z (z+w)+asepFiniteRangeCylinderTagNorm ρ V g hG z+
      asepFiniteRangePhysicalSwapNorm f (-z) w+asepFiniteRangeCylinderTagNorm ρ V g hG w+
      asepFiniteRangePhysicalSwapNorm f (-(z+w)) (-w):=by
  intro f
  let α:=asepFiniteRangeTagHopBulkFirst z w
  let β:=α*asepFiniteRangePalmEquiv z
  let γ:=β*asepFiniteRangeTagHopBulkMiddle z w
  let δ:=γ*asepFiniteRangePalmEquiv w
  let L:=asepFiniteRangeTagHopBulkLast z w
  let H1:=asepFiniteRangeCylinderPrefixDiff ρ V g 1 α
  let H2:=asepFiniteRangeCylinderTagPrefix ρ V g z α
  let H3:=asepFiniteRangeCylinderPrefixDiff ρ V g β (asepFiniteRangeTagHopBulkMiddle z w)
  let H4:=asepFiniteRangeCylinderTagPrefix ρ V g w γ
  let H5:=asepFiniteRangeCylinderPrefixDiff ρ V g δ L
  let H:=H1+H2+H3+H4+H5
  let D:=asepFiniteRangeCylinderTagPrefix ρ V g (z+w) 1
  have he:δ*L=asepFiniteRangePalmEquiv (z+w):=by
    apply Equiv.ext
    intro x
    exact asepFiniteRangeTagHopPermutation z w hz hw hy x
  have hP1:α (squeezeSite z)=squeezeSite (z+w):=asepFiniteRangeTagHopFirstVacancy z w
  have hP2:γ (squeezeSite w)=squeezeSite (z+w):=asepFiniteRangeTagHopSecondVacancy z w hz
  have hp:∀η,‖(D:ActualPalmBoundedObservable) η‖≤‖(H:ActualPalmBoundedObservable) η‖:=by
    intro η
    let F:=actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g
    have hD:(D:ActualPalmBoundedObservable) η=
      (1-(actualBulkOccupancy (η (squeezeSite (z+w))):ℂ))*(F (η∘asepFiniteRangePalmEquiv (z+w))-F η):=by
      unfold D
      rw [asepFiniteRangeCylinderTagPrefixEval ρ hρ hρ1 V g hG]
      simp only [one_mul]
      rfl
    rw [hD]
    by_cases hVac:η (squeezeSite (z+w))=false
    · have h1:(H1:ActualPalmBoundedObservable) η=F (η∘α)-F η:=by
        unfold H1
        rw [asepFiniteRangeCylinderPrefixDiffEval]
        simp only [one_mul]
        rfl
      have h2:(H2:ActualPalmBoundedObservable) η=F (η∘β)-F (η∘α):=by
        unfold H2
        rw [asepFiniteRangeCylinderTagPrefixEval ρ hρ hρ1 V g hG]
        change (1-(actualBulkOccupancy (η (α (squeezeSite z))):ℂ))*(F (η∘β)-F (η∘α))=_
        rw [hP1,hVac];simp [actualBulkOccupancy]
      have h3:(H3:ActualPalmBoundedObservable) η=F (η∘γ)-F (η∘β):=asepFiniteRangeCylinderPrefixDiffEval ρ V g β _ η
      have h4:(H4:ActualPalmBoundedObservable) η=F (η∘δ)-F (η∘γ):=by
        unfold H4
        rw [asepFiniteRangeCylinderTagPrefixEval ρ hρ hρ1 V g hG]
        change (1-(actualBulkOccupancy (η (γ (squeezeSite w))):ℂ))*(F (η∘δ)-F (η∘γ))=_
        rw [hP2,hVac];simp [actualBulkOccupancy]
      have h5:(H5:ActualPalmBoundedObservable) η=F (η∘asepFiniteRangePalmEquiv (z+w))-F (η∘δ):=by
        unfold H5
        rw [asepFiniteRangeCylinderPrefixDiffEval,he]
      have hH:(H:ActualPalmBoundedObservable) η=F (η∘asepFiniteRangePalmEquiv (z+w))-F η:=by
        change (H1:ActualPalmBoundedObservable) η+(H2:ActualPalmBoundedObservable) η+(H3:ActualPalmBoundedObservable) η+
          (H4:ActualPalmBoundedObservable) η+(H5:ActualPalmBoundedObservable) η=_
        rw [h1,h2,h3,h4,h5]
        abel
      rw [hH,hVac]
      simp [actualBulkOccupancy]
    · have hTrue:η (squeezeSite (z+w))=true:=Bool.eq_true_of_not_eq_false hVac
      rw [hTrue];simp [actualBulkOccupancy]
  have hN:=asepFiniteRangeSupL2NormMonotone ρ hρ hρ1 D H hp
  let T:=actualPalmSupClosureL2Map ρ hρ hρ1
  change ‖T D‖≤‖T H‖ at hN
  have htri:‖T H‖≤‖T H1‖+‖T H2‖+‖T H3‖+‖T H4‖+‖T H5‖:=by
    unfold H
    simp only [map_add]
    exact (norm_add_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans
      (add_le_add_right ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)) _)) _)
  have htotal:=hN.trans htri
  unfold D H1 H2 H3 H4 H5 T at htotal
  rw [asepFiniteRangeCylinderTagPrefixL2Norm ρ hρ hρ1 V g hG,
      asepFiniteRangeCylinderPrefixDiffL2Norm ρ hρ hρ1 V g hG,
      asepFiniteRangeCylinderTagPrefixL2Norm ρ hρ hρ1 V g hG,
      asepFiniteRangeCylinderPrefixDiffL2Norm ρ hρ hρ1 V g hG,
      asepFiniteRangeCylinderTagPrefixL2Norm ρ hρ hρ1 V g hG,
      asepFiniteRangeCylinderPrefixDiffL2Norm ρ hρ hρ1 V g hG] at htotal
  exact htotal

#print axioms asepFiniteRangeTagTwoHopEnergy
end
end ASEPTwoPin
