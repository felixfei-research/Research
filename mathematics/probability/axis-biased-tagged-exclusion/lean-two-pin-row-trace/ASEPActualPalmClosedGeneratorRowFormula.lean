import ASEPActualDegreeOneBulkReversePhysicalPair
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmGlobalBulkRow (ρ:ℝ) (z:Site) (f:Finset Site→ℂ) (B:Finset Site):ℂ:=
  (∑x∈actualPalmBulkAffectedSites B z,actualPalmBulkRowRemainder ρ z x f B)+
    (Real.sqrt (ρ*(1-ρ)):ℂ)*(f (insert (squeezeSite (-z)) B)-f (insert (squeezeSite z) B))

def actualPalmGlobalGeneratorRow (ρ:ℝ) (p:Fin 4→ℝ) (f:Finset Site→ℂ) (B:Finset Site):ℂ:=
  ∑i:Fin 4,(p i:ℂ)*(actualPalmGlobalBulkRow ρ (actualPalmDirection (actualNearestTagKind i)) f B+
      actualPalmTaggedMarkOperator ρ (actualNearestTagKind i) f B)

theorem actualPalmGlobalRowCylinderExact (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (f:Finset Site→ℂ)
    (hf:∀B,¬B⊆V→f B=0) (B:Finset Site):
    actualPalmCylinderGenerator ρ p V f B=actualPalmGlobalGeneratorRow ρ p f B:=by
  unfold actualPalmCylinderGenerator actualPalmGlobalGeneratorRow
  apply Finset.sum_congr rfl
  intro i hi
  unfold actualPalmDirectionGenerator actualPalmGlobalBulkRow
  rw [actualPalmBulkGeneratorRowFormula ρ V _ (by fin_cases i <;> decide) f hf B]

theorem actualPalmVacancyRowContinuous {α:Type*} [TopologicalSpace α] (ρ:ℝ) (a B:Site) (C:Finset Site)
    (f:α→Finset Site→ℂ) (hf:∀D,Continuous (fun x=>f x D)):
    Continuous (fun x=>actualVacancyBlock ρ a (f x) C):=by
  by_cases h:a∈C
  · simp_rw [actualVacancyBlock_occ _ _ _ _ h]
    exact (continuous_const.mul (hf C)).sub (continuous_const.mul (hf _))
  · simp_rw [actualVacancyBlock_empty _ _ _ _ h]
    exact (continuous_const.mul (hf C)).sub (continuous_const.mul (hf _))

theorem actualPalmBulkOperatorRowContinuous (ρ:ℝ) (z x:Site) (B:Finset Site):
    Continuous (fun f:GlobalCloudL2=>actualPalmBulkSiteOperator ρ z x f B):=by
  unfold actualPalmBulkSiteOperator
  split_ifs
  · exact continuous_const
  · unfold actualBulkDirectedMarkOperator actualBulkDirectedRateBlock actualOccupiedBlock
    apply Continuous.sub
    · apply actualPalmVacancyRowContinuous (B:=(0,0))
      intro D
      unfold actualCloudPermutation
      exact ((actualPalmL2CoeffEval _).continuous).sub ((actualPalmL2CoeffEval _).continuous)
    · apply actualPalmVacancyRowContinuous (B:=(0,0))
      intro D
      apply actualPalmVacancyRowContinuous (B:=(0,0))
      intro C
      unfold actualCloudPermutation
      exact ((actualPalmL2CoeffEval _).continuous).sub ((actualPalmL2CoeffEval _).continuous)

theorem actualPalmTagOperatorRowContinuous (ρ:ℝ) (j:TaggedShiftKind) (B:Finset Site):
    Continuous (fun f:GlobalCloudL2=>actualPalmTaggedMarkOperator ρ j f B):=by
  unfold actualPalmTaggedMarkOperator
  apply actualPalmVacancyRowContinuous (B:=(0,0))
  intro C
  simp_rw [actualPalmTaggedDifferenceExact]
  unfold actualCloudPermutation
  exact ((actualPalmL2CoeffEval _).continuous).sub ((actualPalmL2CoeffEval _).continuous)

theorem actualPalmGlobalBulkRowContinuous (ρ:ℝ) (z:Site) (B:Finset Site):
    Continuous (fun f:GlobalCloudL2=>actualPalmGlobalBulkRow ρ z f B):=by
  unfold actualPalmGlobalBulkRow
  apply Continuous.add
  · apply continuous_finset_sum
    intro x hx
    unfold actualPalmBulkRowRemainder
    apply (actualPalmBulkOperatorRowContinuous ρ z x B).sub
    apply continuous_const.mul
    unfold actualPuncturedDifference
    split_ifs
    · exact continuous_const
    · apply Continuous.sub <;> unfold actualPalmInsertionCoefficient <;> split_ifs
      all_goals first | exact continuous_const | exact (actualPalmL2CoeffEval _).continuous
  · exact continuous_const.mul (((actualPalmL2CoeffEval _).continuous).sub ((actualPalmL2CoeffEval _).continuous))

theorem actualPalmGlobalGeneratorRowContinuous (ρ:ℝ) (p:Fin 4→ℝ) (B:Finset Site):
    Continuous (fun f:GlobalCloudL2=>actualPalmGlobalGeneratorRow ρ p f B):=by
  unfold actualPalmGlobalGeneratorRow
  apply continuous_finset_sum
  intro i hi
  exact continuous_const.mul ((actualPalmGlobalBulkRowContinuous ρ _ B).add (actualPalmTagOperatorRowContinuous ρ _ B))

theorem actualPalmGeneratorClosedGraphRowExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure) (B:Finset Site):
    a.2 B=actualPalmGlobalGeneratorRow ρ p a.1 B:=by
  let K:Set (GlobalCloudL2×GlobalCloudL2):={q|q.2 B=actualPalmGlobalGeneratorRow ρ p q.1 B}
  have hclosed:IsClosed K:=isClosed_eq ((actualPalmL2CoeffEval B).continuous.comp continuous_snd)
    ((actualPalmGlobalGeneratorRowContinuous ρ p B).comp continuous_fst)
  have hsub:(↑(actualPalmCylinderGraph ρ p):Set (GlobalCloudL2×GlobalCloudL2))⊆K:=by
    intro q hq
    obtain ⟨V,g,hG,rfl⟩:=actualPalmCylinderGraphExactPair ρ hρ hρ1 p hp hpos q hq
    exact actualPalmGlobalRowCylinderExact ρ p V g hG B
  exact closure_minimal hsub hclosed (by simpa only [←Submodule.topologicalClosure_coe] using ha)

#print axioms actualPalmGlobalRowCylinderExact
#print axioms actualPalmGlobalGeneratorRowContinuous
#print axioms actualPalmGeneratorClosedGraphRowExact
end
end ASEPTwoPin
