import ASEPActualPalmCommonPinLowRadiusMass
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualPalmMergedDriftCLM (ρ:ℝ) (v:Fin 2→ℝ):GlobalCloudL2→L[ℂ]GlobalCloudL2:=
  ∑ j:Fin 2,((ρ*v j/2:ℝ):ℂ) •
    (actualCloudPermutationCLM (jointSiteShiftEquiv (Pi.single j 1))-
      actualCloudPermutationCLM (jointSiteShiftEquiv (-(Pi.single j 1))))

theorem actualPalmMergedDriftCLM_apply (ρ:ℝ) (v:Fin 2→ℝ) (u:GlobalCloudL2):
    actualPalmMergedDriftCLM ρ v u=actualPalmMergedOrdinaryDriftCloud ρ v u:=by
  unfold actualPalmMergedDriftCLM actualPalmMergedOrdinaryDriftCloud actualPalmOrdinaryAxisSkewCloud
  rw [Fin.sum_univ_two,Fin.sum_univ_two]
  rfl

def actualPalmMergedPinPair (ρ:ℝ) (v:Fin 2→ℝ) (a:Site) (u g:GlobalCloudL2):ℂ:=
  actualCylinderCoefficientInner g (actualPinCreation a (actualPalmMergedOrdinaryDriftCloud ρ v u))

theorem actualPalmMergedPinPairInner (ρ:ℝ) (v:Fin 2→ℝ) (a:Site) (u g:GlobalCloudL2):
    actualPalmMergedPinPair ρ v a u g=inner ℂ (actualPinSliceCLM a g) (actualPalmMergedDriftCLM ρ v u):=by
  have hU:Summable fun B:Finset Site=>‖actualPalmMergedOrdinaryDriftCloud ρ v u B‖^2:=by
    simpa using (lp.memℓp (actualPalmMergedOrdinaryDriftCloud ρ v u)).summable (by norm_num)
  have hG:Summable fun B:Finset Site=>‖g B‖^2:=by simpa using (lp.memℓp g).summable (by norm_num)
  unfold actualPalmMergedPinPair
  rw [actualPinCreationCoefficientAdjoint a _ _ hU hG,actualPalmMergedDriftCLM_apply,actualGlobalCloudInnerExact]
  rfl

theorem actualPalmMergedPinPairContinuous (ρ:ℝ) (v:Fin 2→ℝ) (a:Site):
    Continuous (fun q:GlobalCloudL2×GlobalCloudL2=>actualPalmMergedPinPair ρ v a q.1 q.2):=by
  simp_rw [actualPalmMergedPinPairInner]
  exact ((actualPinSliceCLM a).continuous.comp continuous_snd).inner ((actualPalmMergedDriftCLM ρ v).continuous.comp continuous_fst)

theorem actualPalmMergedPinSingleShiftExpand (n:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (a:Site) (u g:GlobalCloudL2)
    (hU:∀B,B.card≠n→u B=0) (hG:∀B,B.card≠n+1→g B=0):
    actualPalmMergedPinPair ρ v a u g=
      ∑ j:Fin 2,((ρ*v j/2:ℝ):ℂ)*
        (actualCommonPinSingleShift a (Pi.single j 1) u g-actualCommonPinSingleShift a (-(Pi.single j 1)) u g):=by
  have hu:Summable fun B:Finset Site=>‖u B‖^2:=by simpa using (lp.memℓp u).summable (by norm_num)
  have hg:Summable fun B:Finset Site=>‖g B‖^2:=by simpa using (lp.memℓp g).summable (by norm_num)
  unfold actualPalmMergedPinPair
  rw [actualPalmCommonPinMergedPair n ρ v a u g hU hG]
  unfold actualCommonPinDriftPair
  rw [←actualFreeMergedOrdinaryDriftSpectrum]
  unfold freeTupleSpectrum
  rw [LinearIsometryEquiv.inner_map_map]
  simp_rw [actualCommonPinSingleShiftExact n a _ u g hu hg hU hG]
  unfold actualFreeMergedOrdinaryDrift actualFreeOrdinaryAxisSkew
  rw [Fin.sum_univ_two,Fin.sum_univ_two,inner_add_right,inner_smul_right,inner_smul_right]
  simp only [inner_sub_right]
  ring

#print axioms actualPalmMergedDriftCLM_apply
#print axioms actualPalmMergedPinPairInner
#print axioms actualPalmMergedPinPairContinuous
#print axioms actualPalmMergedPinSingleShiftExpand
end
end ASEPTwoPin
