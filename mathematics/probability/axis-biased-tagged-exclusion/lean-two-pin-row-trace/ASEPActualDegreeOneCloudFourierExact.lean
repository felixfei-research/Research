import ASEPActualDegreeOneCloudReferenceExact
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualDegreeOneCloudAxisExact (u:JointOrbitSeq):
  complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)=
    4*(actualDegreeOneAxisCost u (jointIndex 1 0)+actualDegreeOneAxisCost u (jointIndex 0 1)):=by
  rw [actualDegreeOneCloudReferenceExact]
  rw [←jointIndexEquiv.tsum_eq (fun x:Site=>∑i:Fin 4,ENNReal.ofReal (‖u (actualPalmSiteIndex x)-u (actualPalmSiteIndex (neighborAt x i))‖^2))]
  have hi (q:Fin 2→ℤ):actualPalmSiteIndex (jointIndexEquiv q)=q:=by funext i;fin_cases i <;> rfl
  have hh (q:Fin 2→ℤ) (i:Fin 4):actualPalmSiteIndex (neighborAt (jointIndexEquiv q) i)=
    q-(if i=0 then -(jointIndex 1 0) else if i=1 then jointIndex 1 0 else if i=2 then -(jointIndex 0 1) else jointIndex 0 1):=by
    funext j
    fin_cases i <;> fin_cases j <;> simp [actualPalmSiteIndex,actualPalmSiteAxis,neighborAt,jointIndexEquiv,jointIndex,Pi.sub_apply,Matrix.cons_val_zero,Matrix.cons_val_one] <;> omega
  dsimp only
  simp_rw [hi,hh]
  have hN (q k:Fin 2→ℤ):‖u q-u (q-k)‖=‖u (q-k)-u q‖:=norm_sub_rev _ _
  simp_rw [hN]
  simp only [Fin.sum_univ_four]
  simp only [ENNReal.tsum_add]
  change 2*(actualDegreeOneAxisCost u (-(jointIndex 1 0))+actualDegreeOneAxisCost u (jointIndex 1 0)+actualDegreeOneAxisCost u (-(jointIndex 0 1))+actualDegreeOneAxisCost u (jointIndex 0 1))=_
  rw [actualDegreeOneAxisCost_neg,actualDegreeOneAxisCost_neg]
  ring

theorem actualDegreeOneReferenceFourierExact (u:JointOrbitSeq):
    complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)=
      4*(∫⁻ z:UnitTorus2,ENNReal.ofReal (scalarTorusSymbol z*‖jointMomentumSpectrum u z‖^2)):=by
  rw [actualDegreeOneCloudAxisExact]
  rw [actualDegreeOneAxisLIntegral,actualDegreeOneAxisLIntegral]
  congr 1
  unfold scalarTorusSymbol
  have hn (z:UnitTorus2) (k:Fin 2→ℤ):0≤‖mFourier k z-1‖^2*‖jointMomentumSpectrum u z‖^2:=by positivity
  simp_rw [add_mul,ofReal_add (hn _ _) (hn _ _)]
  symm
  apply lintegral_add_left'
  exact (scalarAxis_integrable _ u).aemeasurable.ennreal_ofReal

#print axioms actualDegreeOneCloudAxisExact
#print axioms actualDegreeOneReferenceFourierExact
end
end ASEPTwoPin
