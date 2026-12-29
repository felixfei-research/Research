import ASEPActualPalmConveyorRaiseHighLowParent
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

def actualPalmConveyorRaiseCLM (rev:Bool):GlobalCloudL2→L[ℂ]GlobalCloudL2:=
  if rev then actualCloudPermutationCLM (actualPalmSiteEquiv .verticalForward).symm-actualCloudPermutationCLM tyEquiv.symm
  else actualCloudPermutationCLM (actualPalmSiteEquiv .verticalForward)-actualCloudPermutationCLM tyEquiv

theorem actualPalmConveyorRaiseCLMVal (rev:Bool) (u:GlobalCloudL2) (B:Finset Site):
    actualPalmConveyorRaiseCLM rev u B=actualVerticalAnchorConveyorDifference rev u B:=by
  cases rev <;> rfl

theorem actualPalmConveyorRaisePairInner (rev:Bool) (b:Site) (u v:GlobalCloudL2):
    actualPalmConveyorRaisePair rev b u v=inner ℂ (actualPinSliceCLM b v) (actualPalmConveyorRaiseCLM rev u):=by
  have hu:Summable fun B:Finset Site=>‖u B‖^2:=by simpa using (lp.memℓp u).summable (by norm_num)
  have hv:Summable fun B:Finset Site=>‖v B‖^2:=by simpa using (lp.memℓp v).summable (by norm_num)
  unfold actualPalmConveyorRaisePair
  rw [actualPinCreationCoefficientAdjoint b _ _ (actualVerticalAnchorConveyorDifferenceL2 rev u hu) hv,actualGlobalCloudInnerExact]
  unfold actualCylinderCoefficientInner
  simp_rw [actualPalmConveyorRaiseCLMVal]
  rfl

theorem actualPalmConveyorRaisePairContinuous (rev:Bool) (b:Site):
    Continuous (fun q:GlobalCloudL2×GlobalCloudL2=>actualPalmConveyorRaisePair rev b q.1 q.2):=by
  simp_rw [actualPalmConveyorRaisePairInner]
  exact ((actualPinSliceCLM b).continuous.comp continuous_snd).inner
    ((actualPalmConveyorRaiseCLM rev).continuous.comp continuous_fst)

theorem actualPalmConveyorRaisePairPlateauIdentity (rev:Bool) (b:Site) (u v U V:GlobalCloudL2) (s t:ℝ):
    actualPalmConveyorRaisePair rev b u V-actualPalmConveyorRaisePair rev b U v=
      ((t:ℂ)-(s:ℂ))*actualPalmConveyorRaisePair rev b u v+
      actualPalmConveyorRaisePair rev b u (V-(t:ℂ) • v)-actualPalmConveyorRaisePair rev b (U-(s:ℂ) • u) v:=by
  simp only [actualPalmConveyorRaisePairInner,map_sub,map_smul,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  ring

#print axioms actualPalmConveyorRaisePairInner
#print axioms actualPalmConveyorRaisePairContinuous
#print axioms actualPalmConveyorRaisePairPlateauIdentity
end
end ASEPTwoPin
