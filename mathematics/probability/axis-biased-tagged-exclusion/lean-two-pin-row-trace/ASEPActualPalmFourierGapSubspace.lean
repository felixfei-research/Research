import ASEPActualPalmProjectedDissipativeResolvent
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualJointOrbitExtractionLinear (n:ℕ) (A:JointDegreeRep n):GlobalCloudL2→ₗ[ℂ] JointOrbitSeq where
  toFun f:=physicalJointSeq n f (actualReferenceVecL2 f) A
  map_add' u v:=by apply lp.ext;funext q;rfl
  map_smul' c u:=by apply lp.ext;funext q;rfl

theorem actualJointOrbitExtractionNorm (n:ℕ) (A:JointDegreeRep n) (f:GlobalCloudL2):
    ‖actualJointOrbitExtractionLinear n A f‖≤‖f‖:=by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [actualJointOrbitNormSquare,show ‖f‖^2=∑'B:Finset Site,‖f B‖^2 by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) f]
  change (∑'q:Fin 2→ℤ,‖f (jointPhysicalShift A q)‖^2)≤_
  exact tsum_le_tsum_of_inj (jointPhysicalShift A) (jointPhysicalShift_injective A) (fun _ _=>sq_nonneg _) (fun _=>le_rfl)
    ((actualReferenceVecL2 f).comp_injective (jointPhysicalShift_injective A)) (actualReferenceVecL2 f)

def actualJointOrbitExtractionCLM (n:ℕ) (A:JointDegreeRep n):GlobalCloudL2→L[ℂ] JointOrbitSeq:=
  (actualJointOrbitExtractionLinear n A).mkContinuous 1 (fun f=>by simpa using actualJointOrbitExtractionNorm n A f)

def actualTorusBallSpectrumLinear (δ:ℝ):TorusL2→ₗ[ℂ] TorusL2 where
  toFun:=ballSpectrum δ
  map_add' u v:=by
    apply Lp.ext
    filter_upwards [ballSpectrum_ae δ (u+v),ballSpectrum_ae δ u,ballSpectrum_ae δ v,
      Lp.coeFn_add u v,Lp.coeFn_add (ballSpectrum δ u) (ballSpectrum δ v)] with z h1 h2 h3 h4 h5
    rw [h1,h5,Pi.add_apply,h2,h3]
    by_cases hz:z∈actualMomentumBall δ
    · simp only [Set.indicator_of_mem hz];exact h4
    · simp only [Set.indicator_of_notMem hz,zero_add]
  map_smul' c u:=by
    apply Lp.ext
    filter_upwards [ballSpectrum_ae δ (c • u),ballSpectrum_ae δ u,
      Lp.coeFn_smul c u,Lp.coeFn_smul c (ballSpectrum δ u)] with z h1 h2 h3 h4
    change ballSpectrum δ (c • u) z=(c • ballSpectrum δ u: TorusL2) z
    rw [h1,h4,Pi.smul_apply,h2]
    by_cases hz:z∈actualMomentumBall δ
    · simp only [Set.indicator_of_mem hz];exact h3
    · simp only [Set.indicator_of_notMem hz,smul_zero]

theorem actualTorusBallSpectrumNorm (δ:ℝ) (u:TorusL2):‖ballSpectrum δ u‖≤‖u‖:=by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [ballSpectrum_ae δ u] with z hz
  rw [hz]
  by_cases h:z∈actualMomentumBall δ
  · rw [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

def actualTorusBallSpectrumCLM (δ:ℝ):TorusL2→L[ℂ] TorusL2:=
  (actualTorusBallSpectrumLinear δ).mkContinuous 1 (fun u=>by simpa using actualTorusBallSpectrumNorm δ u)

def actualPalmDegreeAtMostSubmodule (m:ℕ):Submodule ℂ GlobalCloudL2:=
  ⨅ B: {B:Finset Site // m<B.card},LinearMap.ker (actualPalmL2CoeffEval B.1)

theorem actualPalmDegreeAtMostSubmoduleMem (m:ℕ) (f:GlobalCloudL2):
    f∈actualPalmDegreeAtMostSubmodule m↔actualDegreeAtMost m f:=by
  unfold actualPalmDegreeAtMostSubmodule actualDegreeAtMost
  rw [Submodule.mem_iInf]
  constructor
  · intro h B hB;exact h ⟨B,hB⟩
  · intro h B;exact h B.1 B.2

theorem actualPalmDegreeAtMostSubmoduleClosed (m:ℕ):IsClosed (actualPalmDegreeAtMostSubmodule m:Set GlobalCloudL2):=by
  have he:(actualPalmDegreeAtMostSubmodule m:Set GlobalCloudL2)=
      ⋂ B:{B:Finset Site // m<B.card},{f:GlobalCloudL2|f B.1=0}:=by
    ext f
    change f∈actualPalmDegreeAtMostSubmodule m↔f∈⋂ B:{B:Finset Site // m<B.card},{f:GlobalCloudL2|f B.1=0}
    rw [Set.mem_iInter,actualPalmDegreeAtMostSubmoduleMem]
    exact ⟨fun h B=>h B.1 B.2,fun h B hB=>h ⟨B,hB⟩⟩
  rw [he]
  exact isClosed_iInter (fun B=>isClosed_eq (actualPalmL2CoeffEval B.1).continuous continuous_const)

def actualPalmLowOrbitSpectrumCLM (δ:ℝ) (n:ℕ) (A:JointDegreeRep n):GlobalCloudL2→L[ℂ] TorusL2:=
  (actualTorusBallSpectrumCLM δ).comp (mFourierBasis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (actualJointOrbitExtractionCLM n A))

def actualPalmFiniteFourierGapSubmodule (m:ℕ) (δ:ℝ):Submodule ℂ GlobalCloudL2:=
  actualPalmDegreeAtMostSubmodule m ⊓ ⨅ n:ℕ,⨅ A:JointDegreeRep (n+1),LinearMap.ker (actualPalmLowOrbitSpectrumCLM δ (n+1) A)

theorem actualPalmFiniteFourierGapSubmoduleMem (m:ℕ) (δ:ℝ) (f:GlobalCloudL2):
    f∈actualPalmFiniteFourierGapSubmodule m δ↔
      actualDegreeAtMost m f∧∀n:ℕ,∀A:JointDegreeRep (n+1),ballSpectrum δ
        (jointMomentumSpectrum (physicalJointSeq (n+1) f (actualReferenceVecL2 f) A))=0:=by
  unfold actualPalmFiniteFourierGapSubmodule
  rw [Submodule.mem_inf,actualPalmDegreeAtMostSubmoduleMem]
  simp_rw [Submodule.mem_iInf,LinearMap.mem_ker]
  rfl

theorem actualPalmFiniteFourierGapSubmoduleClosed (m:ℕ) (δ:ℝ):
    IsClosed (actualPalmFiniteFourierGapSubmodule m δ:Set GlobalCloudL2):=by
  have he:(actualPalmFiniteFourierGapSubmodule m δ:Set GlobalCloudL2)=
    (actualPalmDegreeAtMostSubmodule m:Set GlobalCloudL2)∩⋂n:ℕ,⋂A:JointDegreeRep (n+1),{f:GlobalCloudL2|actualPalmLowOrbitSpectrumCLM δ (n+1) A f=0}:=by
    ext f
    change f∈actualPalmFiniteFourierGapSubmodule m δ↔f∈actualPalmDegreeAtMostSubmodule m ∧ f∈⋂n:ℕ,⋂A:JointDegreeRep (n+1),{f:GlobalCloudL2|actualPalmLowOrbitSpectrumCLM δ (n+1) A f=0}
    rw [actualPalmFiniteFourierGapSubmoduleMem,actualPalmDegreeAtMostSubmoduleMem]
    simp_rw [Set.mem_iInter,Set.mem_setOf_eq]
    rfl
  rw [he]
  exact (actualPalmDegreeAtMostSubmoduleClosed m).inter (isClosed_iInter (fun n=>isClosed_iInter (fun A=>isClosed_eq
    (actualPalmLowOrbitSpectrumCLM δ (n+1) A).continuous continuous_const)))

#print axioms actualJointOrbitExtractionNorm
#print axioms actualTorusBallSpectrumNorm
#print axioms actualPalmDegreeAtMostSubmoduleMem
#print axioms actualPalmDegreeAtMostSubmoduleClosed
#print axioms actualPalmFiniteFourierGapSubmoduleMem
#print axioms actualPalmFiniteFourierGapSubmoduleClosed
end
end ASEPTwoPin
