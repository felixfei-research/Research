import ASEPFiniteRangeRelativeExpectationNormSquare
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeRelativeRealExpectationAdd (W:Finset Site) (ρ:ℝ) (F G:(Site→Bool)→ℝ):
    asepFiniteRangeRelativeMaskRealExpectation W ρ (fun η=>F η+G η)=
      asepFiniteRangeRelativeMaskRealExpectation W ρ F+asepFiniteRangeRelativeMaskRealExpectation W ρ G:=by
  unfold asepFiniteRangeRelativeMaskRealExpectation
  simp_rw [mul_add,Finset.sum_add_distrib]

theorem asepFiniteRangeCycleDirectionTruePair {ι:Type*} [Fintype ι]
    (v:ι↪Site) (e:ι≃ι) (V:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (f g:Finset Site→ℂ) (hf:∀B,¬B⊆V→f B=0) (hg:∀B,¬B⊆V→g B=0) (i:ι):
    let W:=asepFiniteRangeCyclePlacementSupport v e (asepFiniteRangeCyclePlacements v e V) V
    let z:=v (e i)-v i
    let s:=Real.sqrt (ρ*(1-ρ))
    asepFiniteRangeRelativeMaskExpectation W ρ
      (fun η=>asepFiniteRangeDirectionTestSum V z (actualCylinderEval ρ s V g) η (fun a=>star (actualCylinderEval ρ s V f η)*a))=
        inner ℂ (actualPalmCylinderLp V f hf) (asepFiniteRangeCylinderGeneratorLp ρ {z} (fun _=>1) V g hg):=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  let z:=v (e i)-v i
  let W:=asepFiniteRangeCyclePlacementSupport v e (asepFiniteRangeCyclePlacements v e V) V
  let F:=actualCylinderEval ρ s V f
  let G:=actualCylinderEval ρ s V g
  have H:=funext (asepFiniteRangeDirectionTestPairGenerator ρ hρ hρ1 V f g hg z)
  rw [H]
  have HS:=asepFiniteRangeCycleDirectionPairSupport v e V F G
    (actualPalmCylinderEvalObservableSupport ρ s V f) (actualPalmCylinderEvalObservableSupport ρ s V g) i
  change actualPalmObservableSupport W (fun η=>asepFiniteRangeDirectionTestSum V z G η (fun a=>star (F η)*a)) at HS
  rw [H] at HS
  exact asepFiniteRangeRelativeExpectationPairInner ρ hρ hρ1 V _ W f _ hf
    (asepFiniteRangeCylinderGeneratorSupport ρ {z} (fun _=>1) V g hg) HS

theorem asepFiniteRangeCycleDirectionTrueEnergy {ι:Type*} [Fintype ι]
    (v:ι↪Site) (e:ι≃ι) (V:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (f:Finset Site→ℂ) (hf:∀B,¬B⊆V→f B=0) (i:ι) (hz:v (e i)-v i≠0):
    let W:=asepFiniteRangeCyclePlacementSupport v e (asepFiniteRangeCyclePlacements v e V) V
    let z:=v (e i)-v i
    let s:=Real.sqrt (ρ*(1-ρ))
    asepFiniteRangeRelativeMaskRealExpectation W ρ
      (fun η=>asepFiniteRangeDirectionTestSum V z (actualCylinderEval ρ s V f) η (fun a=>‖a‖^2))=
        asepFiniteRangeTrueCylinderPhysicalEnergy ρ {z} (fun _=>1) V f hf:=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  let z:=v (e i)-v i
  let W:=asepFiniteRangeCyclePlacementSupport v e (asepFiniteRangeCyclePlacements v e V) V
  let F:=actualCylinderEval ρ s V f
  let D:=fun (x:Option Site)=>asepFiniteRangeSupArrowDifference V F (actualPalmCylinderEvalObservableSupport ρ s V f) _
    (actualPalmCylinderUniformBoundEval ρ s V f) (z,x)
  have H(x:Option Site) (hx:∀a,x=some a→a∈actualPalmBulkAffectedSites V z):
      asepFiniteRangeRelativeMaskRealExpectation W ρ (fun η=>‖F (asepFiniteRangeArrowUpdate (z,x) η)-F η‖^2)=
        ‖actualPalmSupClosureL2Map ρ hρ hρ1 (D x)‖^2:=by
    exact asepFiniteRangeRelativeExpectationNormSquare W ρ hρ hρ1 (D x)
      (asepFiniteRangeCycleDirectionArrowSupport v e V F (actualPalmCylinderEvalObservableSupport ρ s V f) i x hx)
  unfold asepFiniteRangeDirectionTestSum
  rw [asepFiniteRangeRelativeRealExpectationAdd,←asepFiniteRangeRelativeRealExpectationSum,H none (by simp)]
  rw [Finset.sum_congr rfl (fun x hx=>H (some x) (by intro a ha;cases ha;exact hx))]
  have H0:=asepFiniteRangeActualPhysicalArrowEnergyExact ρ hρ hρ1 {z} (by simpa using hz)
    (fun _=>1) (fun _=>zero_le_one) V f hf (actualPalmBulkAffectedSites V) (fun _ _=>Finset.Subset.rfl)
  dsimp only at H0
  rw [Finset.sum_singleton,one_mul] at H0
  exact H0

#print axioms asepFiniteRangeCycleDirectionTruePair
#print axioms asepFiniteRangeCycleDirectionTrueEnergy
end
end ASEPTwoPin
