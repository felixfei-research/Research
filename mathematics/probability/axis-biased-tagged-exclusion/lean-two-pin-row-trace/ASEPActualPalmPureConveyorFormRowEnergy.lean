import ASEPActualPalmPureConveyorRowSector
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1500000

def actualPureConveyorLp (rev:Bool) (u:GlobalCloudL2):GlobalCloudL2:=
  actualCloudPermutationLp (if rev then successorEquiv else successorEquiv.symm) u-u

theorem actualPureConveyorLpVal (rev:Bool) (u:GlobalCloudL2) (B:Finset Site):
    actualPureConveyorLp rev u B=actualOrientedConveyorDifference rev u B:=by
  cases rev <;> rfl

def actualPureConveyorPair (rev:Bool) (u v:GlobalCloudL2):ℂ:=
  inner ℂ v (actualPureConveyorLp rev u)

theorem actualPureConveyorPairTsum (rev:Bool) (u v:GlobalCloudL2):
    actualPureConveyorPair rev u v=∑'B,star (v B)*actualOrientedConveyorDifference rev u B:=by
  rw [actualPureConveyorPair,actualGlobalCloudInnerExact]
  unfold actualCylinderCoefficientInner
  simp_rw [actualPureConveyorLpVal]

theorem actualPureConveyorSkewPairExact (u v:GlobalCloudL2):
    actualPureConveyorSkewL2 u v=actualPureConveyorPair false u v-star (actualPureConveyorPair false v u):=by
  have hu:Summable fun B:Finset Site=>‖u B‖^2:=by simpa using (lp.memℓp u).summable (by norm_num)
  have hv:Summable fun B:Finset Site=>‖v B‖^2:=by simpa using (lp.memℓp v).summable (by norm_num)
  unfold actualPureConveyorSkewL2
  rw [count_integral_eq_tsum _ (actualPureConveyorTerm_integrable u v hu hv),count_integral_eq_tsum _ (actualPureConveyorTerm_integrable v u hv hu),actualPureConveyorPairTsum,actualPureConveyorPairTsum]
  rfl

theorem actualPureConveyorLpInner (rev:Bool) (u v:GlobalCloudL2):
    inner ℂ (actualPureConveyorLp rev v) (actualPureConveyorLp rev u)=
      -actualPureConveyorPair rev u v-star (actualPureConveyorPair rev v u):=by
  let e:Site≃Site:=if rev then successorEquiv else successorEquiv.symm
  have he:actualCloudPermutationLp e.symm (actualCloudPermutationLp e v)=v:=by
    rw [actualCloudPermutationLpComp]
    have h: e.symm*e=Equiv.refl Site:=by apply Equiv.ext;intro x;simp
    rw [h]
    apply lp.ext;funext B;change v (B.map (Equiv.refl Site).toEmbedding)=v B;simp
  have huu:inner ℂ (actualCloudPermutationLp e v) (actualCloudPermutationLp e u)=inner ℂ v u:=by
    rw [actualCloudPermutationLpAdjoint,he]
  unfold actualPureConveyorLp actualPureConveyorPair
  change inner ℂ (actualCloudPermutationLp e v-v) (actualCloudPermutationLp e u-u)=-inner ℂ v (actualCloudPermutationLp e u-u)-star (inner ℂ u (actualCloudPermutationLp e v-v))
  simp only [inner_sub_left,inner_sub_right,huu,star_sub]
  rw [←inner_conj_symm u (actualCloudPermutationLp e v),←inner_conj_symm u v]
  simp only [starRingEnd_apply,star_star]
  ring

theorem actualPureConveyorPairReverseAdjoint (u v:GlobalCloudL2):
    actualPureConveyorPair true u v=star (actualPureConveyorPair false v u):=by
  unfold actualPureConveyorPair actualPureConveyorLp
  simp only [Bool.false_eq_true,if_false,inner_sub_right,star_sub]
  rw [actualCloudPermutationLpAdjoint,←inner_conj_symm,←inner_conj_symm]
  simp

theorem actualPureConveyorPairDecompose (u v:GlobalCloudL2):
    2*actualPureConveyorPair false u v=actualPureConveyorSkewL2 u v-
       inner ℂ (actualPureConveyorLp false v) (actualPureConveyorLp false u):=by
  rw [actualPureConveyorSkewPairExact,actualPureConveyorLpInner]
  ring

#print axioms actualPureConveyorPairDecompose
#print axioms actualPureConveyorPairReverseAdjoint
end
end ASEPTwoPin
