import ASEPActualFreeContinuousMultiplier
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def seqEvalCLM (I:Type*) (i:I):lp (fun _:I=>ℂ) 2→L[ℂ] ℂ:=
  (show lp (fun _:I=>ℂ) 2→ₗ[ℂ] ℂ from
    {toFun:=fun u=>u i,map_add':=fun u v=>by rw [lp.coeFn_add];rfl,map_smul':=fun c u=>by simp [lp.coeFn_smul]}).mkContinuous 1
     (fun u=>by simpa using lp.norm_apply_le_norm (by norm_num:(2:ℝ≥0∞)≠0) u i)

def freeWeightedSeqCLM {n:ℕ} (u:FreeTupleSequence n):C(UnitTorus2,ℂ)→L[ℂ] FreeTupleSequence n:=
  (mFourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (continuousMultiplierCLM volume freeTotalMomentum (freeTotalMomentum_continuous n) (freeTupleSpectrum u))

def orbitWeightedSeqCLM (u:JointOrbitSeq):C(UnitTorus2,ℂ)→L[ℂ] JointOrbitSeq:=
  (mFourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (continuousMultiplierCLM volume id continuous_id (jointMomentumSpectrum u))

theorem freeWeightedMonomial {n:ℕ} (u:FreeTupleSequence n) (p:Fin 2→ℤ):
    freeWeightedSeqCLM u (mFourier p)=freeTupleShift (freeDiagonalIndex p) u:=by
  change mFourierBasis.repr (continuousMultiplier volume freeTotalMomentum (freeTotalMomentum_continuous n) (mFourier p) (freeTupleSpectrum u))=_
  unfold freeTupleShift
  apply congrArg mFourierBasis.repr
  apply Lp.ext
  filter_upwards [continuousMultiplier_ae volume freeTotalMomentum (freeTotalMomentum_continuous n) (mFourier p) (freeTupleSpectrum u),
    freeSpectrumShift_ae (freeDiagonalIndex p) (freeTupleSpectrum u)] with z h1 h2
  rw [h1,h2,freeDiagonalCharacter]

theorem orbitWeightedMonomial (u:JointOrbitSeq) (p:Fin 2→ℤ):
    orbitWeightedSeqCLM u (mFourier p)=actualJointShift p u:=by
  change mFourierBasis.repr (continuousMultiplier volume id continuous_id (mFourier p) (jointMomentumSpectrum u))=_
  unfold actualJointShift jointSpectrumToOrbit
  apply congrArg mFourierBasis.repr
  apply Lp.ext
  filter_upwards [continuousMultiplier_ae volume id continuous_id (mFourier p) (jointMomentumSpectrum u),
    jointSpectralShift_ae p (jointMomentumSpectrum u)] with z h1 h2
  rw [h1,h2]
  rfl

theorem continuousFourierDenseEquality (F G:C(UnitTorus2,ℂ)→L[ℂ] ℂ)
    (h:∀ p:Fin 2→ℤ,F (mFourier p)=G (mFourier p)) (f:C(UnitTorus2,ℂ)):F f=G f:=by
  let P:Submodule ℂ C(UnitTorus2,ℂ):=LinearMap.ker (F-G)
  have hp:IsClosed (P:Set C(UnitTorus2,ℂ)):=ContinuousLinearMap.isClosed_ker (F-G)
  have hs:Set.range (mFourier (d:=Fin 2))⊆P:=by
    rintro x ⟨p,rfl⟩
    change F (mFourier p)-G (mFourier p)=0
    rw [h,sub_self]
  have hspan:Submodule.span ℂ (Set.range (mFourier (d:=Fin 2)))≤P:=Submodule.span_le.mpr hs
  have hc:((mFourierSubalgebra (Fin 2):StarSubalgebra ℂ C(UnitTorus2,ℂ)):Set C(UnitTorus2,ℂ))⊆P:=by
    intro x hx
    apply hspan
    rw [←mFourierSubalgebra_coe]
    exact hx
  have hcl:closure ((mFourierSubalgebra (Fin 2):StarSubalgebra ℂ C(UnitTorus2,ℂ)):Set C(UnitTorus2,ℂ))⊆P:=hp.closure_subset_iff.mpr hc
  have hf:f∈closure ((mFourierSubalgebra (Fin 2):StarSubalgebra ℂ C(UnitTorus2,ℂ)):Set C(UnitTorus2,ℂ)):=by
    rw [←StarSubalgebra.topologicalClosure_coe,mFourierSubalgebra_closure_eq_top]
    trivial
  have hm:=hcl hf
  exact sub_eq_zero.mp hm

theorem freeAxisOrbitContinuousMultiply {n:ℕ} (a:FreeAxisDirection n) (r:FreeAxisRep a)
    (u:FreeTupleSequence n) (f:C(UnitTorus2,ℂ)):
    freeAxisOrbitSeq a r (freeWeightedSeqCLM u f)=orbitWeightedSeqCLM (freeAxisOrbitSeq a r u) f:=by
  apply Subtype.ext;funext q
  let F: C(UnitTorus2,ℂ)→L[ℂ] ℂ:=(seqEvalCLM (FreeTupleIndex n→ℤ) (freeAxisBaseShift a r q)).comp (freeWeightedSeqCLM u)
  let G: C(UnitTorus2,ℂ)→L[ℂ] ℂ:=(seqEvalCLM (Fin 2→ℤ) q).comp (orbitWeightedSeqCLM (freeAxisOrbitSeq a r u))
  change F f=G f
  apply continuousFourierDenseEquality F G
  intro p
  change freeAxisOrbitSeq a r (freeWeightedSeqCLM u (mFourier p)) q=orbitWeightedSeqCLM (freeAxisOrbitSeq a r u) (mFourier p) q
  rw [freeWeightedMonomial,orbitWeightedMonomial,freeAxisOrbitShift]

#print axioms freeAxisOrbitContinuousMultiply
end
end ASEPTwoPin
