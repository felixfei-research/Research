import ASEPActualPalmMeanOrdinarySquaredCutoffZero
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualTyJointSiteEquiv:tyEquiv=jointSiteShiftEquiv (Pi.single (1:Fin 2) 1):=by
  apply Equiv.ext;intro x;rcases x with ⟨x,y⟩
  simp [jointSiteShiftEquiv,horizontalShiftEquiv,verticalShiftEquiv,horizontalShiftSite,verticalShiftSite,tyEquiv,ty,tyInv]

theorem actualPalmMeanConveyorSquaredCutoffExact (n:ℕ) (hn:0<n)
    (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1) (g:GlobalCloudL2):
    (actualOrdinaryTranslationSkewPair (actualPalmSiteEquiv .verticalForward)
      (actualFixedCutoffLp n hn p hp hb (actualFixedCutoffLp n hn p hp hb g)) g).re=
      -(actualRPFormL2
        (actualFixedCutoffLp n hn p hp hb (actualFixedCutoffLp n hn p hp hb (actualCloudPermutationLp tyEquiv.symm g)))
        (actualCloudPermutationLp tyEquiv.symm g)).re:=by
  let F:=actualFixedCutoffLp n hn p hp hb
  have he:tyEquiv.symm=jointSiteShiftEquiv (-(Pi.single (1:Fin 2) (1:ℤ))):=by
    rw [actualTyJointSiteEquiv,←actualJointSiteShiftSymmNeg (Pi.single (1:Fin 2) (1:ℤ))];simp
  have hcomm (u:GlobalCloudL2):actualCloudPermutationLp tyEquiv.symm (F u)=F (actualCloudPermutationLp tyEquiv.symm u):=by
    rw [he];exact (actualFixedCutoffOrdinaryCommute n hn p hp hb _ u).symm
  rw [actualPalmVerticalMeanConveyorRP,Complex.sub_re,actualTyJointSiteEquiv,
    actualMeanOrdinarySquaredCutoffZero,zero_sub]
  -- The corrected physical chart conjugation uses inverse ordinary vertical translation.
  rw [←actualTyJointSiteEquiv]

  change -(actualRPFormL2 (actualCloudPermutationLp tyEquiv.symm (F (F g))) (actualCloudPermutationLp tyEquiv.symm g)).re=_
  rw [hcomm (F g),hcomm g]

#print axioms actualPalmMeanConveyorSquaredCutoffExact
end
end ASEPTwoPin
