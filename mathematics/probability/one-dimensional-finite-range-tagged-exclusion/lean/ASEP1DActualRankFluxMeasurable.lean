import ASEP1DActualRankFluxIdentity
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem physicalLabelRank_measurable (u z j:ℤ):Measurable (fun η=>physicalLabelRank η u z j):=by
  unfold physicalLabelRank ordinaryRankIncrement
  have hE:MeasurableSet {η:ℤ→Bool|orderPosition η j=u}:=(measurableSet_singleton _).preimage (orderPosition_measurable j)
  have hA:Measurable (fun η=>strictBetweenCount (palmOccupation η) u (u+z)):=by
    unfold strictBetweenCount
    apply Finset.measurable_sum
    intro x hx
    exact (measurable_of_countable (fun b:Bool=>if b then (1:ℤ) else 0)).comp (palmOccupation_eval_measurable x)
  have hB:Measurable (fun η=>if 0<z then strictBetweenCount (palmOccupation η) u (u+z) else -strictBetweenCount (palmOccupation η) u (u+z)):=by split_ifs;exact hA;exact hA.neg
  exact measurable_const.add (Measurable.ite hE hB ((measurable_of_countable fun x:ℤ=>-jumpCurrent x u (u+z)).comp (orderPosition_measurable j)))
theorem physicalRankCorrection_measurable (u z j:ℤ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F):
    Measurable (fun η=>physicalRankCorrection η u z F j):=by
  unfold physicalRankCorrection
  exact (((measurable_of_countable (fun x:ℤ=>(x:ℝ))).comp (physicalLabelRank_measurable u z j)).add
    (hF.comp (orderReroot_variable_measurable _ _ (orderArrowUpdate_measurable u z) (physicalLabelRank_measurable u z j)))).sub
    (measurable_const.add (hF.comp (orderReroot_variable_measurable _ _ (orderArrowUpdate_measurable u z) measurable_const)))
theorem physicalRankFlux_measurable (u z j:ℤ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F):
    Measurable (fun η=>physicalRankFlux η u z F j):=by
  unfold physicalRankFlux
  apply Finset.measurable_sum
  intro i hi
  split_ifs
  · exact physicalRankCorrection_measurable u z i F hF
  · exact measurable_const
theorem gatedPhysicalRankFlux_measurable (u z j:ℤ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F):
    Measurable (fun η=>gatedPhysicalRankFlux η u z F j):=by
  unfold gatedPhysicalRankFlux
  exact Measurable.ite (orderArrowGate_measurable u z) (physicalRankFlux_measurable u z j F hF) measurable_const
theorem actualRankFlux_measurable (S:Finset ℤ) (p:ℤ→ℝ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F):
    Measurable (actualRankFlux S p F):=by
  unfold actualRankFlux
  apply Finset.measurable_sum
  intro z hz
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro u hu
  exact gatedPhysicalRankFlux_measurable u z 0 F hF
#print axioms physicalLabelRank_measurable
#print axioms physicalRankCorrection_measurable
#print axioms physicalRankFlux_measurable
#print axioms gatedPhysicalRankFlux_measurable
#print axioms actualRankFlux_measurable
end
end ASEP1D
