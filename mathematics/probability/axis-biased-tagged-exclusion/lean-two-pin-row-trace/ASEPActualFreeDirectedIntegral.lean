import ASEPActualFreeTupleAxisMove
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def absoluteTupleMoveMass {n:ℕ} (g:Finset Site→ℂ) (m:AbsoluteTupleMove n):ℝ≥0∞:=
  ENNReal.ofReal (‖tupleZeroExtension g m.val.1-tupleZeroExtension g (absoluteTupleAfter m)‖^2)

theorem actualTupleMoveSpectrumMass (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (m:ActualTupleMove n):
    AEMeasurable (fun z:UnitTorus2=>actualTupleMoveMass (actualReferenceFiberOfSpectrum n hn g hg z) m) volume ∧
    (∫⁻ z:UnitTorus2,actualTupleMoveMass (actualReferenceFiberOfSpectrum n hn g hg z) m)=
      ∑' k:Fin 2→ℤ,absoluteTupleMoveMass g (absoluteTupleFromAnchor m k):=by
  let u:=actualTupleMoveLineSeq n hn g hg m
  have h:(fun z:UnitTorus2=>ENNReal.ofReal (‖jointMomentumSpectrum u z‖^2))=ᵐ[volume]
    (fun z=>actualTupleMoveMass (actualReferenceFiberOfSpectrum n hn g hg z) m):=by
    filter_upwards [actualTupleMoveLineSpectrum n hn g hg m] with z hz
    unfold actualTupleMoveMass;rw [hz]
  refine ⟨(actualSpectrumNorm_aemeasurable u).congr h,?_⟩
  rw [←lintegral_congr_ae h,actualSpectrumNorm_lintegral]
  apply tsum_congr;intro k
  unfold absoluteTupleMoveMass
  rw [←absoluteTupleGradientLine n hn g hg m k]

theorem actualTupleMovesDirectIntegral (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    (∫⁻ z:UnitTorus2,∑' m:ActualTupleMove n,actualTupleMoveMass (actualReferenceFiberOfSpectrum n hn g hg z) m)=
      ∑' m:AbsoluteTupleMove n,absoluteTupleMoveMass g m:=by
  letI:Countable (ActualTupleMove n):=Function.Injective.countable (f:=fun m:ActualTupleMove n=>m.val) Subtype.val_injective
  rw [lintegral_tsum (fun m=>(actualTupleMoveSpectrumMass n hn g hg m).1)]
  simp_rw [(actualTupleMoveSpectrumMass n hn g hg _).2]
  rw [←ENNReal.tsum_prod (f:=fun (m:ActualTupleMove n) (k:Fin 2→ℤ)=>absoluteTupleMoveMass g (absoluteTupleFromAnchor m k))]
  exact (absoluteTupleMoveEquiv n).symm.tsum_eq (absoluteTupleMoveMass g)

theorem absoluteFreeAxisMass {n:ℕ} (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (a:FreeAxisDirection n) (k:FreeTupleIndex n→ℤ):
    absoluteTupleMoveMass g (absoluteFreeAxisMove a k)=
      ENNReal.ofReal (‖actualFreeTupleSeq n g hg (k+freeAxisStep a)-actualFreeTupleSeq n g hg k‖^2):=by
  unfold absoluteTupleMoveMass
  rw [absoluteFreeAxisMove_after,norm_sub_rev]
  rfl

theorem actualFreeDirectedAxisSum (n:ℕ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    (∑' m:AbsoluteTupleMove n,absoluteTupleMoveMass g m)=
      ∑' a:FreeAxisDirection n,∑' k:FreeTupleIndex n→ℤ,
         ENNReal.ofReal (‖actualFreeTupleSeq n g hg (k+freeAxisStep a)-actualFreeTupleSeq n g hg k‖^2):=by
  rw [←(absoluteFreeAxisEquiv n).tsum_eq (absoluteTupleMoveMass g)]
  change (∑' a:FreeAxisDirection n×(FreeTupleIndex n→ℤ),absoluteTupleMoveMass g (absoluteFreeAxisMove a.1 a.2))=_
  simp_rw [absoluteFreeAxisMass g hg]
  exact ENNReal.tsum_prod (f:=fun (a:FreeAxisDirection n) (k:FreeTupleIndex n→ℤ)=>ENNReal.ofReal (‖actualFreeTupleSeq n g hg (k+freeAxisStep a)-actualFreeTupleSeq n g hg k‖^2))

#print axioms actualTupleMovesDirectIntegral
#print axioms actualFreeDirectedAxisSum
end
end ASEPTwoPin
