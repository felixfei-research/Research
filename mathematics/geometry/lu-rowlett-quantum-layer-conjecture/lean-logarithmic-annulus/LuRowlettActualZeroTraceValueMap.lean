import LuRowlettActualPoissonGradientProjection
open MeasureTheory Filter Set Real Metric ENNReal
open scoped Topology InnerProductSpace
namespace LuRowlettLogPotential
noncomputable section

namespace AnnularSmoothTest

theorem valueZero : zeroTest.value=0:=by simp [value,zeroTest,planarScalarLpZero]

theorem valueAdd (A B:AnnularSmoothTest) :
    (addTest A B).value=A.value+B.value:=by unfold value addTest; exact planarScalarLpAdd A.φ B.φ A.φL2 B.φL2

theorem valueSmul (c:ℝ) (A:AnnularSmoothTest) :
    (smulTest c A).value=c • A.value:=by unfold value smulTest; exact planarScalarLpSmul c A.φ A.φL2

theorem valueNormBound (T:AnnularSmoothTest) : ‖T.value‖≤4*‖T.grad‖:=by
  have h:=actualAnnularTestPoincare T
  rw [←planarScalarLpNormSq T.φ T.φL2,←planarScalarLpNormSq T.dx T.dxL2] at h
  have hg:=T.gradNormSq
  rw [←planarScalarLpNormSq T.dx T.dxL2,←planarScalarLpNormSq T.dy T.dyL2] at hg
  have hs:‖T.value‖^2≤16*‖T.grad‖^2:=by
    unfold value; rw [hg]; nlinarith [sq_nonneg ‖planarScalarLp T.dy T.dyL2‖]
  by_contra! hb
  have hp:0<‖T.value‖+4*‖T.grad‖:=by linarith [norm_nonneg T.grad]
  nlinarith only [mul_lt_mul_of_pos_left hb hp,hs]

theorem valueDeterminedByGradient (A B:AnnularSmoothTest) (h:A.grad=B.grad) : A.value=B.value := by
  let T:=addTest A (smulTest (-1) B)
  have hg:T.grad=0:=by
    unfold T
    rw [gradAdd,gradSmul,h]
    simp
  have hv:T.value=0:=norm_eq_zero.mp (le_antisymm (by simpa [hg] using T.valueNormBound) (norm_nonneg _))
  unfold T at hv; rw [valueAdd,valueSmul,neg_smul,one_smul] at hv
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hv)
end AnnularSmoothTest

def gradientTestValue (v:annularTestGradients) : AnnularScalarL2 :=
  (Classical.choose v.property).value

theorem gradientTestValueEq (T:AnnularSmoothTest) (v:annularTestGradients) (h:T.grad=v.val) :
    gradientTestValue v=T.value := by
  exact AnnularSmoothTest.valueDeterminedByGradient _ T ((Classical.choose_spec v.property).trans h.symm)

def gradientTestValueLinear : annularTestGradients →ₗ[ℝ] AnnularScalarL2 where
  toFun:=gradientTestValue
  map_add':=by
    intro a b
    let A:=Classical.choose a.property
    let B:=Classical.choose b.property
    have ha:A.grad=a.val:=Classical.choose_spec a.property
    have hb:B.grad=b.val:=Classical.choose_spec b.property
    rw [gradientTestValueEq (AnnularSmoothTest.addTest A B) (a+b) (by rw [AnnularSmoothTest.gradAdd,ha,hb]; rfl),
      gradientTestValueEq A a ha,gradientTestValueEq B b hb,AnnularSmoothTest.valueAdd]
  map_smul':=by
    intro c a
    let A:=Classical.choose a.property
    have ha:A.grad=a.val:=Classical.choose_spec a.property
    rw [gradientTestValueEq (AnnularSmoothTest.smulTest c A) (c • a) (by rw [AnnularSmoothTest.gradSmul,ha]; rfl),
      gradientTestValueEq A a ha,AnnularSmoothTest.valueSmul]
    rfl

theorem gradientTestValueBound (v:annularTestGradients) : ‖gradientTestValueLinear v‖≤4*‖v‖:=by
  let T:=Classical.choose v.property
  have he:T.grad=v.val:=Classical.choose_spec v.property
  change ‖gradientTestValue v‖≤4*‖v.val‖
  rw [gradientTestValueEq T v he,←he];exact T.valueNormBound

def gradientTestValueCLM : annularTestGradients →L[ℝ] AnnularScalarL2 :=
  gradientTestValueLinear.mkContinuous 4 gradientTestValueBound

def gradientClosureInclusion : annularTestGradients →L[ℝ] closedAnnularTestGradients :=
  (Submodule.inclusion (Submodule.le_topologicalClosure annularTestGradients)).mkContinuous 1 (fun _=>by simp)

theorem gradientClosureInclusionIsometry : Isometry gradientClosureInclusion := by
  intro x y
  rfl

theorem gradientClosureDense : DenseRange gradientClosureInclusion := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hx:x.val∈closure (annularTestGradients:Set AnnularGradientL2):=by
    simpa [closedAnnularTestGradients,Submodule.topologicalClosure_coe] using x.property
  obtain ⟨y,hy,hxy⟩:=Metric.mem_closure_iff.mp hx ε hε
  let z:annularTestGradients:=⟨y,hy⟩
  refine ⟨gradientClosureInclusion z,⟨z,rfl⟩,?_⟩
  exact hxy

def closedGradientValueCLM : closedAnnularTestGradients →L[ℝ] AnnularScalarL2 :=
  gradientTestValueCLM.extend gradientClosureInclusion gradientClosureDense gradientClosureInclusionIsometry.isUniformInducing

theorem closedGradientValueEq (T:AnnularSmoothTest) :
    closedGradientValueCLM ⟨T.grad,Submodule.le_topologicalClosure _ ⟨T,rfl⟩⟩=T.value := by
  let v:annularTestGradients:=⟨T.grad,⟨T,rfl⟩⟩
  change closedGradientValueCLM (gradientClosureInclusion v)=T.value
  unfold closedGradientValueCLM
  rw [ContinuousLinearMap.extend_eq]
  exact gradientTestValueEq T v rfl

/-- The actual zero-boundary Poisson correction has both a gradient and an
L² value; the latter is the continuous extension of the unique test value
along the actual gradient completion. -/
def poissonCorrectionValue (v:AnnularGradientL2) : AnnularScalarL2 :=
  closedGradientValueCLM ⟨poissonGradientCorrection v,Submodule.orthogonalProjectionFn_mem v⟩

theorem actualPoissonValueVanishing {ι:Type*} {l:Filter ι} (V:ι→AnnularGradientL2)
    (h:∀ ε>0,∀ᶠ i in l,∀ T:AnnularSmoothTest,
      |⟪V i,T.grad⟫_ℝ|≤ε*Real.sqrt T.energy) :
    Tendsto (fun i=>poissonCorrectionValue (V i)) l (𝓝 0) := by
  have hg:=(actualPoissonGradientVanishing V h).1
  have hSub:Tendsto (fun i=>(⟨poissonGradientCorrection (V i),Submodule.orthogonalProjectionFn_mem (V i)⟩:closedAnnularTestGradients)) l (𝓝 0):=
    tendsto_subtype_rng.mpr hg
  simpa [poissonCorrectionValue] using closedGradientValueCLM.continuous.continuousAt.tendsto.comp hSub

#print axioms closedGradientValueCLM
#print axioms actualPoissonValueVanishing
end
end LuRowlettLogPotential
