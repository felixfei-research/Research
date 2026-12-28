import ASEPActualPalmPhysicalExchangeSumArrowBound
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmPhysicalBulkFiniteEnergy (p:Fin 4→ℝ) (g:Finset Site→ℂ) (T:Fin 4→Finset Site)
    (U:Fin 4→Site→Finset (Finset Site)):ℝ:=
  ∑i:Fin 4,p i*∑x∈T i,
    if x=0 ∨ x+actualPalmDirection (actualNearestTagKind i)=0 then 0 else
      ∑B∈U i x,‖g (swapSet (squeezeSite x) (squeezeSite (x+actualPalmDirection (actualNearestTagKind i))) B)-g B‖^2

theorem actualPalmCylinderBulkFiniteEnergyBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (T:Fin 4→Finset Site)
    (U:Fin 4→Site→Finset (Finset Site)):
    actualPalmPhysicalBulkFiniteEnergy p g T U≤
      -8*(inner ℂ (actualPalmCylinderLp V g hG) (actualPalmCylinderGeneratorLp ρ p V g hG)).re:=by
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=actualCylinderEval ρ s V g
  let D:=fun (i:Fin 4) (x:Site)=>actualPalmSupArrowDifference V F (actualPalmCylinderEvalObservableSupport ρ s V g) _
      (actualPalmCylinderUniformBoundEval ρ s V g) (i,some x)
  have hh:=actualPalmActualPhysicalArrowEnergySum ρ hρ hρ1 p hp V g hG T
  dsimp only at hh
  change (∑i:Fin 4,p i*∑x∈T i,‖actualPalmSupClosureL2Map ρ hρ hρ1 (D i x)‖^2)≤_ at hh
  have hsite (i:Fin 4) (x:Site):
      (if x=0 ∨ x+actualPalmDirection (actualNearestTagKind i)=0 then 0 else
        ∑B∈U i x,‖g (swapSet (squeezeSite x) (squeezeSite (x+actualPalmDirection (actualNearestTagKind i))) B)-g B‖^2)≤
      4*‖actualPalmSupClosureL2Map ρ hρ hρ1 (D i x)‖^2:=by
    split_ifs with h
    · positivity
    · exact actualPalmPhysicalExchangeSumArrowBound ρ hρ hρ1 p hp V g hG i x
        (fun h0=>h (Or.inl h0)) (fun h0=>h (Or.inr h0)) (U i x)
  calc
    _≤∑i:Fin 4,p i*∑x∈T i,4*‖actualPalmSupClosureL2Map ρ hρ hρ1 (D i x)‖^2:=by
      unfold actualPalmPhysicalBulkFiniteEnergy
      apply Finset.sum_le_sum;intro i _
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _=>hsite i x) (hp i)
    _=4*(∑i:Fin 4,p i*∑x∈T i,‖actualPalmSupClosureL2Map ρ hρ hρ1 (D i x)‖^2):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl;intro i _
      rw [←Finset.mul_sum];ring
    _≤_:=by linarith only [hh]

theorem actualPalmClosedGraphBulkFiniteEnergyBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (T:Fin 4→Finset Site) (U:Fin 4→Site→Finset (Finset Site)):
    actualPalmPhysicalBulkFiniteEnergy p a.1 T U≤-8*(inner ℂ a.1 a.2).re:=by
  let K:Set (GlobalCloudL2×GlobalCloudL2):={a|actualPalmPhysicalBulkFiniteEnergy p a.1 T U≤-8*(inner ℂ a.1 a.2).re}
  have hcont:Continuous (fun a:GlobalCloudL2×GlobalCloudL2=>actualPalmPhysicalBulkFiniteEnergy p a.1 T U):=by
    unfold actualPalmPhysicalBulkFiniteEnergy
    apply continuous_finset_sum;intro i _
    apply continuous_const.mul
    apply continuous_finset_sum;intro x _
    split_ifs
    · exact continuous_const
    · apply continuous_finset_sum;intro B _
      exact ((((actualPalmL2CoeffEval _).continuous.comp continuous_fst).sub
        ((actualPalmL2CoeffEval _).continuous.comp continuous_fst)).norm.pow 2)
  have hclosed:IsClosed K:=isClosed_le hcont (continuous_const.mul (Complex.continuous_re.comp (continuous_fst.inner continuous_snd)))
  have hsub:(↑(actualPalmCylinderGraph ρ p):Set (GlobalCloudL2×GlobalCloudL2))⊆K:=by
    intro q hq
    obtain ⟨V,g,hG,rfl⟩:=actualPalmCylinderGraphExactPair ρ hρ hρ1 p hp hpos q hq
    exact actualPalmCylinderBulkFiniteEnergyBound ρ hρ hρ1 p hp V g hG T U
  exact closure_minimal hsub hclosed (by simpa only [←Submodule.topologicalClosure_coe] using ha)

#print axioms actualPalmCylinderBulkFiniteEnergyBound
#print axioms actualPalmClosedGraphBulkFiniteEnergyBound
end
end ASEPTwoPin
