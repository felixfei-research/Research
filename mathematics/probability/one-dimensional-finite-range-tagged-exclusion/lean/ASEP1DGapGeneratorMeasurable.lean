import ASEP1DGapGeneratorEventual
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
local instance : MeasurableSpace (Finset ℤ):=⊤
local instance : DiscreteMeasurableSpace (Finset ℤ):=⟨fun _=>trivial⟩
theorem gapCylinderArrowOrigins_measurable (V:Finset ℤ) (L:ℤ):Measurable (fun η:ℤ→Bool=>gapCylinderArrowOrigins V η L):=by
  have hI(j:ℤ):Measurable (fun η:ℤ→Bool=>Finset.Icc (orderPosition η j-L) (orderPosition η j+L)):=
    (measurable_of_countable (fun x:ℤ=>Finset.Icc (x-L) (x+L))).comp (orderPosition_measurable j)
  have hUnion:Measurable (fun x:Finset ℤ×Finset ℤ=>x.1∪x.2):=measurable_of_countable _
  have hJ(j:ℤ):Measurable (fun η:ℤ→Bool=>Finset.Icc (orderPosition η j-L) (orderPosition η j+L)∪Finset.Icc (orderPosition η (j+1)-L) (orderPosition η (j+1)+L)):=
    hUnion.comp ((hI j).prodMk (hI (j+1)))
  induction V using Finset.induction_on with
  | empty=>simp [gapCylinderArrowOrigins]
  | @insert j V hj ih=>
    simp only [gapCylinderArrowOrigins,Finset.biUnion_insert] at *
    exact hUnion.comp ((hJ j).prodMk ih)
theorem orderGapGenerator_measurable (S:Finset ℤ) (p:ℤ→ℝ) (L:ℤ) (V:Finset ℤ) (F:(ℤ→ℕ)→ℝ) (hF:Measurable F):
    Measurable (orderGapGenerator S p L V F):=by
  let G:=fun (A:Finset ℤ) (η:ℤ→Bool)=>∑z∈S,p z*∑u∈A,
    (F (gapSequence (orderArrowUpdate η u z))-F (gapSequence η))
  have hG(A:Finset ℤ):Measurable (G A):=by
    unfold G
    apply Finset.measurable_sum;intro z hz
    apply Measurable.const_mul
    apply Finset.measurable_sum;intro u hu
    exact (hF.comp (gapSequence_measurable.comp (orderArrowUpdate_measurable u z))).sub (hF.comp gapSequence_measurable)
  have hProd:Measurable (fun x:Finset ℤ×(ℤ→Bool)=>G x.1 x.2):=measurable_from_prod_countable_right hG
  have hPair:Measurable (fun η:ℤ→Bool=>(gapCylinderArrowOrigins V η L,η)):=(gapCylinderArrowOrigins_measurable V L).prodMk measurable_id
  have hm:=hProd.comp hPair
  change Measurable (orderGapGenerator S p L V F) at hm
  exact hm
#print axioms gapCylinderArrowOrigins_measurable
#print axioms orderGapGenerator_measurable
end
end ASEP1D
