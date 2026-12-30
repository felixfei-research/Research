import ASEP1DActualRankBracketPaths
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def orderArrowGateSet (u z:ℤ):Set (ℤ→Bool):={η|palmOccupation η u=true∧palmOccupation η (u+z)=false}
def orderArrowGateReal (u z:ℤ) (η:ℤ→Bool):ℝ:=if η∈orderArrowGateSet u z then 1 else 0
def orderShiftRange (z:ℤ):Finset ℤ:=Finset.Icc (-|z|) |z|
theorem orderArrowGate_measurable (u z:ℤ):MeasurableSet (orderArrowGateSet u z):=
  ((measurableSet_singleton _).preimage (palmOccupation_eval_measurable u)).inter
    ((measurableSet_singleton _).preimage (palmOccupation_eval_measurable (u+z)))
theorem orderArrowUpdate_measurable (u z:ℤ):Measurable (orderArrowUpdate · u z):=by
  apply measurable_pi_iff.mpr;intro x
  intro A hA
  apply lineCylinderSet_measurable
  refine ⟨(orderArrowReadSet u z {x}).image squeeze,?_⟩
  intro η ξ h
  have H:∀y∈orderArrowReadSet u z {x},palmOccupation η y=palmOccupation ξ y:=by
    intro y hy
    unfold palmOccupation
    by_cases h0:y=0
    · rw [if_pos h0,if_pos h0]
    · rw [if_neg h0,if_neg h0,h _ (Finset.mem_image.mpr ⟨y,hy,rfl⟩)]
  simp only [Set.mem_preimage,orderArrowUpdate_support η ξ u z {x} H x (Finset.mem_singleton_self _)]
theorem orderArrowBranch_integral (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (u z d:ℤ) (F:(ℤ→Bool)→ℝ)
    (hF:Measurable F):
    (∫η in orderArrowBranch u z d,F (orderArrowUpdate η u z) ∂palmMeasure ρ hρ hρ1)=
    ∫η in orderArrowBranch (u+z-d) (-z) (-d),F η ∂palmMeasure ρ hρ hρ1:=by
  rw [←orderArrowBranch_law ρ hρ hρ1 u z d,integral_map (orderArrowUpdate_measurable u z).aemeasurable hF.stronglyMeasurable.aestronglyMeasurable]
theorem orderArrowGate_splitIntegral (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (u z:ℤ) (F:(ℤ→Bool)→ℝ) (hF:Integrable F (palmMeasure ρ hρ hρ1)):
    (∫η in orderArrowGateSet u z,F η ∂palmMeasure ρ hρ hρ1)=
    ∑d∈orderShiftRange z,∫η in orderArrowBranch u z d,F η ∂palmMeasure ρ hρ hρ1:=by
  let μ:=palmMeasure ρ hρ hρ1
  have hE:∀ᵐη∂μ,labTwoSided η:=(ae_rightOccupied ρ hρ hρ1).and (ae_leftOccupied ρ hρ hρ1)
  have he:(orderArrowGateSet u z).indicator F=ᵐ[μ]
      (fun η=>∑d∈orderShiftRange z,(orderArrowBranch u z d).indicator F η):=by
    filter_upwards [hE] with η hη
    by_cases hg:η∈orderArrowGateSet u z
    · let d:=orderArrowShift (palmOccupation η) u z
      have hd:d∈orderShiftRange z:=by unfold orderShiftRange;rw [Finset.mem_Icc,←abs_le];exact orderArrowShift_bound _ _ _
      rw [Set.indicator_of_mem hg,Finset.sum_eq_single d]
      · rw [Set.indicator_of_mem];exact ⟨hη,hg.1,hg.2,rfl⟩
      · intro x hx hxd
        apply Set.indicator_of_notMem
        intro he
        exact hxd he.2.2.2.symm
      · exact fun hn=>False.elim (hn hd)
    · rw [Set.indicator_of_notMem hg]
      symm
      apply Finset.sum_eq_zero;intro d hd
      apply Set.indicator_of_notMem
      intro H;exact hg ⟨H.2.1,H.2.2.1⟩
  rw [←integral_indicator (orderArrowGate_measurable u z),integral_congr_ae he,integral_finset_sum _ (fun d _=>hF.indicator (orderArrowBranch_measurable u z d))]
  simp_rw [integral_indicator (orderArrowBranch_measurable u z _)]
theorem orderArrowGate_gainIntegral (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (u z:ℤ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F)
    (C:ℝ) (hC:∀η,|F η|≤C):
    (∫η in orderArrowGateSet u z,F (orderArrowUpdate η u z) ∂palmMeasure ρ hρ hρ1)=
    ∑d∈orderShiftRange z,∫η in orderArrowBranch (u+z-d) (-z) (-d),F η ∂palmMeasure ρ hρ hρ1:=by
  have H:Integrable (fun η=>F (orderArrowUpdate η u z)) (palmMeasure ρ hρ hρ1):=
    Integrable.of_bound (hF.comp (orderArrowUpdate_measurable u z)).stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun η=>by rw [Real.norm_eq_abs];exact hC _)
  rw [orderArrowGate_splitIntegral ρ hρ hρ1 u z _ H]
  apply Finset.sum_congr rfl;intro d _
  exact orderArrowBranch_integral ρ hρ hρ1 u z d F hF
#print axioms orderArrowGate_measurable
#print axioms orderArrowUpdate_measurable
#print axioms orderArrowBranch_integral
#print axioms orderArrowGate_splitIntegral
#print axioms orderArrowGate_gainIntegral
end
end ASEP1D
