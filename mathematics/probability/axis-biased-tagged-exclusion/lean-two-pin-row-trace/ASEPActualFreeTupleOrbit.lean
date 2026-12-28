import ASEPActualFreeTupleExtension
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualTupleLineSeq (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (x:Fin n→Site):JointOrbitSeq:=by
  classical
  exact if hx:Function.Injective x then (↑(Real.sqrt (n.factorial:ℝ)):ℂ)⁻¹ •
    jointLineSeq n hn (tupleCloud x) (tupleCloud_card x hx) g hg else 0

theorem actualTupleLineSeq_val (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (x:Fin n→Site) (p:Fin 2→ℤ):
    actualTupleLineSeq n hn g hg x p=tupleZeroExtension g (tupleJointShift p x):=by
  classical
  by_cases hx:Function.Injective x
  · unfold actualTupleLineSeq tupleZeroExtension;rw [dif_pos hx,if_pos ((tupleJointShift_inj_iff p x).2 hx),lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,jointLineSeq_val,tupleCloud_jointShift,div_eq_mul_inv]
    exact mul_comm _ _
  · unfold actualTupleLineSeq tupleZeroExtension
    rw [dif_neg hx,if_neg (fun ht=>hx ((tupleJointShift_inj_iff p x).1 ht))]
    rfl

theorem actualTupleLineSpectrum (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (x:Fin n→Site):
    (fun z:UnitTorus2=>jointMomentumSpectrum (actualTupleLineSeq n hn g hg x) z)=ᵐ[volume]
      fun z=>tupleZeroExtension (actualReferenceFiberOfSpectrum n hn g hg z) x:=by
  classical
  by_cases hx:Function.Injective x
  · unfold actualTupleLineSeq
    rw [dif_pos hx]
    change (fun z:UnitTorus2=>mFourierBasis.repr.symm ((↑(Real.sqrt (n.factorial:ℝ)):ℂ)⁻¹ • jointLineSeq n hn (tupleCloud x) (tupleCloud_card x hx) g hg) z)=ᵐ[volume] _
    rw [map_smul]
    change (fun z:UnitTorus2=>((↑(Real.sqrt (n.factorial:ℝ)):ℂ)⁻¹ • jointMomentumSpectrum (jointLineSeq n hn (tupleCloud x) (tupleCloud_card x hx) g hg)) z)=ᵐ[volume] _
    filter_upwards [Lp.coeFn_smul ((↑(Real.sqrt (n.factorial:ℝ)):ℂ)⁻¹) (jointMomentumSpectrum (jointLineSeq n hn (tupleCloud x) (tupleCloud_card x hx) g hg)),
       actualReferenceSpectrum_line n hn g hg (tupleCloud x) (tupleCloud_card x hx)] with z h1 h2
    unfold tupleZeroExtension
    rw [if_pos hx,h1,Pi.smul_apply,smul_eq_mul,h2,div_eq_mul_inv,mul_comm]
  · unfold actualTupleLineSeq
    rw [dif_neg hx]
    change (fun z:UnitTorus2=>mFourierBasis.repr.symm (0:JointOrbitSeq) z)=ᵐ[volume] _
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℂ (2:ℝ≥0∞) (volume:Measure UnitTorus2)] with z hz
    unfold tupleZeroExtension
    rw [if_neg hx,hz]
    rfl

def actualTupleMoveLineSeq (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (m:ActualTupleMove n):JointOrbitSeq:=
  actualTupleLineSeq n hn g hg m.val.1-actualTupleLineSeq n hn g hg (tupleMoveAfter m)

theorem actualTupleMoveLineSpectrum (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (m:ActualTupleMove n):
    (fun z:UnitTorus2=>jointMomentumSpectrum (actualTupleMoveLineSeq n hn g hg m) z)=ᵐ[volume]
      fun z=>tupleZeroExtension (actualReferenceFiberOfSpectrum n hn g hg z) m.val.1-
        tupleZeroExtension (actualReferenceFiberOfSpectrum n hn g hg z) (tupleMoveAfter m):=by
  unfold actualTupleMoveLineSeq jointMomentumSpectrum
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (jointMomentumSpectrum (actualTupleLineSeq n hn g hg m.val.1))
    (jointMomentumSpectrum (actualTupleLineSeq n hn g hg (tupleMoveAfter m))),actualTupleLineSpectrum n hn g hg m.val.1,
    actualTupleLineSpectrum n hn g hg (tupleMoveAfter m)] with z h1 h2 h3
  change (jointMomentumSpectrum (actualTupleLineSeq n hn g hg m.val.1)-jointMomentumSpectrum (actualTupleLineSeq n hn g hg (tupleMoveAfter m))) z=_
  rw [h1,Pi.sub_apply,h2,h3]

#print axioms actualTupleLineSeq_val
#print axioms actualTupleLineSpectrum
#print axioms actualTupleMoveLineSpectrum
end
end ASEPTwoPin
